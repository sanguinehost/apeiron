//! The token-level Kneser–Ney fold: the same interpolated absolute-discounting read as
//! [`crate::count_fold`], over `u32` BPE token ids instead of bytes.
//!
//! A byte fold's alphabet is 256 and its key packs seven context bytes into a `u64`. A BPE fold's
//! alphabet is tens of thousands of ids, so the same budget packs `floor(64 / bits)` symbols, with
//! `bits = ceil(log2(vocab))`: four symbols at 16 bits (65,536 ids) or three at 18 bits (262,144).
//! That is the domain below.
//!
//! The read is modified Kneser–Ney, with one discount per count bucket:
//!
//! ```text
//! p1(c)   = (c1(c) + alpha) / (N1 + alpha·V)
//! pj(c|h) = max(cj(h,c) − Dj(c), 0)/Nj(h) + (Bj(h)/Nj(h))·p(j−1)(c|h')
//! Dj(c)   = D1 if c = 1, D2 if c = 2, D3+ otherwise
//! Bj(h)   = D1·n1(h) + D2·n2(h) + D3·n3(h)
//! ```
//!
//! for every `j` whose context `h` is present, with `n1(h)`, `n2(h)`, `n3(h)` the number of
//! successors of `h` seen once, twice and more. `Bj(h)` is the mass the discounts remove, so the
//! recursion is normalised exactly. The three discounts are the count-of-counts estimates
//! `D1 = n1/(n1 + 2·n2)`, `D2 = 2·n2/(n2 + 2·n3)`, `D3 = 3·n3/(n3 + 2·n4)` over the level's
//! entries, derived from the fit tables and then frozen. This is the base the token bank's gate is
//! measured against: the gate's residual over this read is what the hashed heads add beyond a real
//! n-gram model, rather than beyond an add-one unigram.
//!
//! # Context split
//!
//! [`TokenKn::read`] reads with the fold's own history. Parallel scoring needs many readers over
//! one frozen table, so [`KnContext`] carries the history separately: [`TokenKn::read_at`] reads
//! at any context, and [`KnContext::advance`] moves one without touching counts. The sequential
//! [`TokenKn::push`] is the fit; [`TokenKn::observe`] is the fit's read-then-write pair.
//!
//! # Domain
//!
//! `order ∈ 1..=8`; a symbol outside `vocab` refuses and leaves the state unchanged, as does any
//! count that would leave `u32`. The key is exact packing when `order · bits ≤ 64`, with
//! `bits = ceil(log2(vocab))`, and a rolling 64-bit mix otherwise, so the order is not capped by
//! the width of a `u64` for a wide alphabet.
//!
//! # Complexity
//!
//! `push`, `advance` and `read` are `O(order)` expected time, independent of the sequence length.
//! The space is `O(distinct n-grams)` over the levels actually reached: three count, total and
//! type entries per distinct n-gram, plus the unigram.
//!
//! Grade: `tested`. The Lean normalization statement is
//! `Substrate.Algebra.Neural.KneserNey.kn_normalizes`, an `anchor` on this host; no theorem
//! refines this body.

#![allow(
    clippy::cast_precision_loss,
    clippy::cast_possible_truncation,
    reason = "counts are below 2^53 and the alphabet below 2^24 by construction; the casts are \
              exact in that domain, and the read is f64 by contract"
)]

use crate::map::freq::FreqMap;

/// The default add-`alpha` smoothing of the unigram base.
pub const DEFAULT_ALPHA: f64 = 0.1;

/// How a context key is formed from the history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Keying {
    /// `bits` per symbol packed into a `u64`; exact, and the pre-existing key layout.
    Packed(u32),
    /// A rolling 64-bit mix, for an order whose packed width would exceed `u64`.
    ///
    /// Two distinct n-grams collide with probability `2^-64`; at 2^28 live entries the expected
    /// number of collisions is below `1e-3`, and a collision merges two counts, which the read
    /// smooths over anyway.
    Hashed,
}

/// The odd multiplier of the 64-bit finalizer (the golden-ratio constant).
const GOLDEN: u64 = 0x9E37_79B9_7F4A_7C15;

/// One step of the rolling context mix.
#[inline]
fn mix(context: u64, symbol: u64) -> u64 {
    (context ^ symbol.wrapping_mul(GOLDEN))
        .rotate_left(29)
        .wrapping_mul(0xBF58_476D_1CE4_E5B9)
}

/// The default absolute discount before [`TokenKn::derive_discounts`] runs.
pub const DEFAULT_DISCOUNT: f64 = 0.5;

/// The largest supported order: the key budget of eight symbols is the outer bound.
pub const MAX_ORDER: usize = 8;

/// The successor histogram of one context, as the three counters modified KN needs.
///
/// `n1` and `n2` are the successors seen once and twice; `n3` is the rest. The discounted mass a
/// context gives back is `(D1·n1 + D2·n2 + D3·n3)/total`, which is exactly the mass the count
/// discounts remove — that is the difference from single-discount KN, where the mass is
/// `D·types/total` and every successor is discounted by the same amount.
#[derive(Clone, Copy, Debug, Default)]
struct ContextStat {
    n1: u32,
    n2: u32,
    n3: u32,
    total: u32,
}

impl ContextStat {
    /// The histogram after `count` more observations of one successor, whose old count is `count`.
    ///
    /// A successor moves buckets, so the old bucket loses it: `1 → 2` decrements `n1` and
    /// increments `n2`. Leaving the old bucket in place would over-count the discounted mass and
    /// break normalisation.
    fn increment(self, count: u32) -> Option<Self> {
        let (n1, n2, n3) = match count {
            0 => (self.n1 + 1, self.n2, self.n3),
            1 => (self.n1.saturating_sub(1), self.n2 + 1, self.n3),
            2 => (self.n1, self.n2.saturating_sub(1), self.n3 + 1),
            _ => (self.n1, self.n2, self.n3),
        };
        Some(Self {
            n1,
            n2,
            n3,
            total: self.total.checked_add(1)?,
        })
    }
}

/// An open-addressed `u64 → u32` count table in two parallel arrays: **12 bytes per slot**.
///
/// `FreqMap` fuses `(u64, V)` into one slot, so a `u32` value still occupies 16 bytes there
/// (alignment padding) on top of its control byte. This table stores the keys and the counts in
/// separate arrays, and — the reason it exists — its slot count need not be a power of two: the
/// 4-gram level at 1.109B tokens needs 509M slots, which a power-of-two table rounds to 1G.
///
/// The index is the high half of a 128-bit multiply by the slot count (Lemire's reduction), exact
/// for any slot count. The probe is linear. A key is compared in full, so two keys never merge.
#[derive(Clone, Debug)]
struct PairTable {
    keys: Vec<u64>,
    counts: Vec<u32>,
    len: usize,
}

impl PairTable {
    /// A table of `slots` entries, at least 16.
    fn with_slots(slots: usize) -> Self {
        let slots = slots.max(16);
        Self {
            keys: vec![0; slots],
            counts: vec![0; slots],
            len: 0,
        }
    }

    /// The number of live keys.
    fn len(&self) -> usize {
        self.len
    }

    /// The home slot of `key`: the high half of `hash · slots`.
    #[inline]
    fn index(&self, key: u64) -> usize {
        let slots = self.keys.len() as u128;
        ((u128::from(finalize(key)) * slots) >> 64) as usize
    }

    /// The count of `key`, zero when absent.
    #[inline]
    fn get(&self, key: u64) -> u32 {
        let slots = self.keys.len();
        let mut index = self.index(key);
        for _ in 0..slots {
            let count = self.counts[index];
            if count == 0 || self.keys[index] == key {
                return count;
            }
            index += 1;
            if index == slots {
                index = 0;
            }
        }
        0
    }

    /// Set `key → value`, growing when the load would pass 7/8.
    fn insert(&mut self, key: u64, value: u32) {
        if (self.len + 1) * 8 > self.keys.len() * 7 {
            self.grow();
        }
        self.insert_here(key, value);
    }

    /// Place `key → value` in the current table, growing once if the probe is blocked.
    fn insert_here(&mut self, key: u64, value: u32) {
        let slots = self.keys.len();
        let mut index = self.index(key);
        for _ in 0..slots {
            if self.counts[index] == 0 {
                self.keys[index] = key;
                self.counts[index] = value;
                self.len += 1;
                return;
            }
            if self.keys[index] == key {
                self.counts[index] = value;
                return;
            }
            index += 1;
            if index == slots {
                index = 0;
            }
        }
        panic!("count table probe exhausted at 7/8 load");
    }

    /// Double the slot count and reinsert every live key.
    fn grow(&mut self) {
        let slots = self.keys.len() * 2 + 1;
        let keys = std::mem::take(&mut self.keys);
        let counts = std::mem::take(&mut self.counts);
        self.keys = vec![0; slots];
        self.counts = vec![0; slots];
        self.len = 0;
        for (key, &count) in keys.iter().zip(&counts) {
            if count > 0 {
                self.insert_here(*key, count);
            }
        }
    }

    /// Add one to `key`'s count, inserting it at 1 when absent.
    fn insert_or_increment(&mut self, key: u64) {
        if (self.len + 1) * 8 > self.keys.len() * 7 {
            self.grow();
        }
        let slots = self.keys.len();
        let mut index = self.index(key);
        for _ in 0..slots {
            if self.counts[index] == 0 {
                self.keys[index] = key;
                self.counts[index] = 1;
                self.len += 1;
                return;
            }
            if self.keys[index] == key {
                self.counts[index] = self.counts[index].saturating_add(1);
                return;
            }
            index += 1;
            if index == slots {
                index = 0;
            }
        }
        panic!("count table probe exhausted at 7/8 load");
    }

    /// Visit every live key and its count.
    fn for_each_live(&self, mut visit: impl FnMut(u64, u32)) {
        for (index, &key) in self.keys.iter().enumerate() {
            let count = self.counts[index];
            if count > 0 {
                visit(key, count);
            }
        }
    }

    /// Add counts `1..=4` to `n`.
    fn histogram(&self, n: &mut [u64; 5]) {
        for &count in &self.counts {
            if (1..=4).contains(&count) {
                n[count as usize] += 1;
            }
        }
    }
}

/// A splitmix64 finalizer: the index needs the high bits to carry the packed key's low context
/// bits, which a raw packed key does not.
#[inline]
fn finalize(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// One context length: `counts` keyed by context-symbol, and the successor histogram keyed by
/// context alone.
#[derive(Clone, Debug)]
struct Level {
    /// Counts of `(context, successor)` pairs in a packed 12-byte slot table. `u32` is the compact
    /// representation: a stream long enough to give one pair `2^32` observations is refused by
    /// [`TokenKn::push`].
    counts: PairTable,
    stats: FreqMap<u64, ContextStat>,
    discount: [f64; 3],
}

impl Level {
    fn new(discount: f64) -> Self {
        Self {
            counts: PairTable::with_slots(16),
            stats: FreqMap::with_capacity(8),
            discount: [discount; 3],
        }
    }

    /// The discount of a successor with `count` observations: `D1`, `D2` or `D3+`.
    fn discount_of(&self, count: u32) -> f64 {
        match count {
            0 | 1 => self.discount[0],
            2 => self.discount[1],
            _ => self.discount[2],
        }
    }
}

/// The key of the entry `(context, token)`, in the mode the fold was built with.
#[inline]
fn entry_key(context: u64, token: u32, keying: Keying) -> u64 {
    match keying {
        Keying::Packed(bits) => context << bits | u64::from(token),
        Keying::Hashed => mix(context, u64::from(token)),
    }
}

/// The last `order - 1` tokens, oldest first, plus how many are filled.
///
/// This is the only mutable state a read needs, so a frozen [`TokenKn`] admits one context per
/// worker.
#[derive(Clone, Copy, Debug, Default)]
pub struct KnContext {
    history: [u32; MAX_ORDER],
    filled: usize,
}

impl KnContext {
    /// Drop the history: the next token starts a new document.
    pub const fn reset(&mut self) {
        self.filled = 0;
    }

    /// The number of context tokens currently held (`0..=order - 1`).
    #[must_use]
    pub const fn len(&self) -> usize {
        self.filled
    }

    /// True when no context token is held.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.filled == 0
    }

    /// Move the context forward by `token` without reading; the fold must have `order > 1`.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time.
    pub fn advance(&mut self, token: u32, order: usize, vocab: u32) {
        if order <= 1 || token >= vocab {
            return;
        }
        let symbol = token;
        if self.filled == order - 1 {
            self.history.copy_within(1..self.filled, 0);
            self.history[self.filled - 1] = symbol;
        } else {
            self.history[self.filled] = symbol;
            self.filled += 1;
        }
    }

    /// The keys of every suffix length `1..=depth_max`, in one `O(order)` pass.
    fn keys(&self, depth_max: usize, keying: Keying) -> [u64; MAX_ORDER] {
        let mut keys = [0u64; MAX_ORDER];
        if depth_max == 0 {
            return keys;
        }
        let start = self.filled - depth_max;
        match keying {
            Keying::Packed(bits) => {
                let mut key = 0u64;
                for &symbol in &self.history[start..self.filled] {
                    key = key << bits | u64::from(symbol);
                }
                keys[depth_max] = key;
                for depth in (1..depth_max).rev() {
                    key &= (1u64 << (bits * depth as u32)) - 1;
                    keys[depth] = key;
                }
            }
            Keying::Hashed => {
                // The window is oldest-first, so walking it backward accumulates the hash of the
                // last 1, 2, … symbols: `keys[d]` must be the last `d`, not a prefix of the
                // window, and only the reversed walk gives that.
                let mut key = 0u64;
                for (offset, &symbol) in self.history[start..self.filled].iter().rev().enumerate() {
                    key = mix(key, u64::from(symbol));
                    keys[offset + 1] = key;
                }
            }
        }
        keys
    }
}

/// One pending level write, computed before any lane is stored.
#[derive(Clone, Copy, Default)]
struct Pending {
    live: bool,
    depth: usize,
    shard: usize,
    key: u64,
    context: u64,
    count_next: u32,
    stats_next: ContextStat,
}

/// The context-dependent constants of a read: the successor histogram and discounts of each level.
///
/// A candidate set of `m` tokens re-reads the same context histogram `m` times. [`TokenKn::view`]
/// reads it once; [`TokenKn::read_view`] then needs only the count entry per level. This is the
/// difference between about `3·m` table reads and `m` per token.
#[derive(Clone, Copy, Debug, Default)]
pub struct KnView {
    stat: [ContextStat; MAX_ORDER],
    discount: [[f64; 3]; MAX_ORDER],
    keys: [u64; MAX_ORDER],
    depth_max: usize,
}

impl KnView {
    /// The total successor count of the view's deepest context; zero when the context is unseen.
    #[must_use]
    pub const fn deepest_total(&self) -> u32 {
        self.stat[self.depth_max].total
    }
}

/// The context-count distribution of one level: the sizes a compact layout has to hold.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LevelStats {
    /// Distinct contexts at the level (the number of [`ContextStat`] entries).
    pub contexts: u64,
    /// Distinct `(context, successor)` pairs (the number of count entries).
    pub pairs: u64,
    /// Contexts seen exactly once.
    pub once: u64,
    /// Contexts seen exactly twice.
    pub twice: u64,
    /// Contexts seen more than twice.
    pub more: u64,
    /// Pairs whose context was seen at least twice; a layout that drops singleton contexts keeps
    /// this many pairs.
    pub repeated_pairs: u64,
    /// Contexts seen at least twice.
    pub contexts_ge2: u64,
    /// Pairs whose context was seen at least twice.
    pub pairs_ge2: u64,
    /// Contexts seen at least three times.
    pub contexts_ge3: u64,
    /// Pairs whose context was seen at least three times.
    pub pairs_ge3: u64,
    /// Contexts seen at least four times.
    pub contexts_ge4: u64,
    /// Pairs whose context was seen at least four times.
    pub pairs_ge4: u64,
}

/// The order-`k` Kneser–Ney fold over one token stream.
#[derive(Clone, Debug)]
pub struct TokenKn {
    order: usize,
    vocab: u32,
    /// The bits of one packed symbol, `ceil(log2(vocab))`.
    symbol_bits: u32,
    /// How a key is formed: packed when `order · symbol_bits ≤ 64`, else hashed.
    keying: Keying,
    alpha: f64,
    /// A level whose context total is below this is treated as unseen (the read stops).
    ///
    /// `1` is exact interpolated KN. `2` drops singleton contexts: their successor gets
    /// `(1 − D) + D·p_lower` from the exact read, while the pruned read keeps `p_lower`. The
    /// difference is the estimate a compact layout gives up to avoid storing the singleton level.
    min_total: u32,
    /// `shards[s][d]` is the `(d + 1)`-gram level of shard `s`; `shards[s][0]` is the unigram.
    ///
    /// An entry belongs to the shard of its *context*, so every successor of a context and that
    /// context's [`ContextStat`] live in one shard: a read needs one shard per level, not one
    /// lookup per shard. Every shard counts the unigram, which makes the base identical in all of
    /// them; the read takes shard 0's.
    shards: Vec<Vec<Level>>,
    /// `shards.len() - 1`; the shard index is the high bits of a mixed key.
    shard_mask: usize,
    ctx: KnContext,
    total: i64,
}

/// The shard an entry with context key `key` belongs to.
///
/// The low bits of a packed key are the *newest* symbol, so the shard index mixes first: for a
/// 16-bit alphabet a raw shift would put every bigram in one shard.
#[inline]
fn shard_of(key: u64, mask: usize) -> usize {
    (key.wrapping_mul(GOLDEN) >> 40) as usize & mask
}

impl TokenKn {
    /// A fold of `order` with `alpha = 0.1` and every discount at `0.5`.
    ///
    /// `None` when `order` is outside `1..=8` or `vocab` is zero. An order whose packed width
    /// exceeds `u64` uses hashed keys rather than refusing.
    #[must_use]
    pub fn new(order: usize, vocab: u32) -> Option<Self> {
        Self::with_parameters(order, vocab, DEFAULT_ALPHA, DEFAULT_DISCOUNT)
    }

    /// A fold with explicit smoothing and one discount for every level above the unigram.
    ///
    /// `None` outside the domain; the unigram must be level 0.
    #[must_use]
    pub fn with_parameters(order: usize, vocab: u32, alpha: f64, discount: f64) -> Option<Self> {
        Self::with_shards(order, vocab, alpha, discount, 1)
    }

    /// A fold sharded `shards` ways, which is the unit the parallel fit writes into.
    ///
    /// `shards` is rounded up to a power of two. The read and the sequential fit are identical to
    /// a one-shard fold: sharding changes which table an entry is stored in, not any count.
    ///
    /// # Complexity
    ///
    /// `O(shards · order)` space for the empty tables.
    #[must_use]
    pub fn with_shards(
        order: usize,
        vocab: u32,
        alpha: f64,
        discount: f64,
        shards: usize,
    ) -> Option<Self> {
        if !(1..=MAX_ORDER).contains(&order) || vocab == 0 || shards == 0 {
            return None;
        }
        let symbol_bits = (32 - vocab.saturating_sub(1).leading_zeros()).max(1);
        let keying = if order as u32 * symbol_bits <= 64 {
            Keying::Packed(symbol_bits)
        } else {
            Keying::Hashed
        };
        if !alpha.is_finite() || alpha <= 0.0 || !discount.is_finite() || discount <= 0.0 {
            return None;
        }
        let count = shards.next_power_of_two();
        let shards: Vec<Vec<Level>> = (0..count)
            .map(|_| {
                (0..order)
                    .map(|depth| {
                        if depth == 0 {
                            Level::new(0.0)
                        } else {
                            Level::new(discount)
                        }
                    })
                    .collect()
            })
            .collect();
        Some(Self {
            order,
            vocab,
            symbol_bits,
            keying,
            alpha,
            min_total: 1,
            shards,
            shard_mask: count - 1,
            ctx: KnContext::default(),
            total: 0,
        })
    }

    /// The number of shards the fold was built with.
    #[must_use]
    pub fn shards(&self) -> usize {
        self.shards.len()
    }

    /// The order this fold was built with.
    #[must_use]
    pub const fn order(&self) -> usize {
        self.order
    }

    /// The alphabet size.
    #[must_use]
    pub const fn vocab(&self) -> u32 {
        self.vocab
    }

    /// The bits of one packed symbol, `ceil(log2(vocab))`.
    #[must_use]
    pub const fn symbol_bits(&self) -> u32 {
        self.symbol_bits
    }

    /// True when an order's packed width exceeds `u64` and the keys are hashed.
    #[must_use]
    pub const fn is_hashed(&self) -> bool {
        matches!(self.keying, Keying::Hashed)
    }

    /// The number of tokens folded.
    #[must_use]
    pub const fn total(&self) -> i64 {
        self.total
    }

    /// The number of live count entries at each level, shortest context first.
    #[must_use]
    pub fn table_len(&self) -> Vec<usize> {
        (0..self.order)
            .map(|depth| {
                self.shards
                    .iter()
                    .map(|shard| shard[depth].counts.len())
                    .sum()
            })
            .collect()
    }

    /// The three count-of-counts discounts of the level with `depth` context symbols.
    #[must_use]
    pub fn discounts(&self, depth: usize) -> Option<[f64; 3]> {
        self.shards
            .first()
            .and_then(|shard| shard.get(depth))
            .map(|level| level.discount)
    }

    /// The context total below which a level is treated as unseen: `1` is exact KN.
    #[must_use]
    pub const fn min_total(&self) -> u32 {
        self.min_total
    }

    /// Drop every context seen fewer than `min_total` times from the read.
    ///
    /// The counts stay in the tables; this changes the read, not the fit. `1` restores exact KN,
    /// `2` is the pruned model a compact level layout can store without singletons.
    pub fn set_min_total(&mut self, min_total: u32) {
        self.min_total = min_total.max(1);
    }

    /// The context-count distribution at `depth`, summed over the shards.
    ///
    /// `depth == 0` has no context entries; its counts are the unigram's distinct tokens. The
    /// method walks every [`ContextStat`] of the level, so it is `O(contexts)` and is a sizing
    /// diagnostic, not part of the read.
    #[must_use]
    pub fn level_stats(&self, depth: usize) -> Option<LevelStats> {
        let shards = self.shards.first()?;
        shards.get(depth)?;
        if depth == 0 {
            let pairs = self.shards.first()?[0].counts.len() as u64;
            return Some(LevelStats {
                contexts: pairs,
                pairs,
                ..LevelStats::default()
            });
        }
        let mut stats = LevelStats::default();
        for shard in &self.shards {
            let level = &shard[depth];
            stats.pairs += level.counts.len() as u64;
            for stat in level.stats.values() {
                stats.contexts += 1;
                match stat.total {
                    0 | 1 => stats.once += 1,
                    2 => stats.twice += 1,
                    _ => stats.more += 1,
                }
                if stat.total >= 2 {
                    let distinct = u64::from(stat.n1) + u64::from(stat.n2) + u64::from(stat.n3);
                    stats.repeated_pairs += distinct;
                    stats.contexts_ge2 += 1;
                    stats.pairs_ge2 += distinct;
                }
                if stat.total >= 3 {
                    stats.contexts_ge3 += 1;
                    stats.pairs_ge3 += u64::from(stat.n1) + u64::from(stat.n2) + u64::from(stat.n3);
                }
                if stat.total >= 4 {
                    stats.contexts_ge4 += 1;
                    stats.pairs_ge4 += u64::from(stat.n1) + u64::from(stat.n2) + u64::from(stat.n3);
                }
            }
        }
        Some(stats)
    }

    /// The number of context tokens currently held (`0..=order - 1`).
    #[must_use]
    pub const fn context_len(&self) -> usize {
        self.ctx.filled
    }

    /// The current context, for [`TokenKn::read_at`].
    #[must_use]
    pub const fn context(&self) -> &KnContext {
        &self.ctx
    }

    /// Drop the context but keep the counts: the next token starts a new document.
    pub fn reset(&mut self) {
        self.ctx.reset();
    }

    /// Move the context forward without changing any count. Frozen scoring uses this after a read.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time.
    pub fn advance(&mut self, token: u32) {
        self.ctx.advance(token, self.order, self.vocab);
    }

    /// Fold one observed `token` into every level whose context is complete, then advance.
    ///
    /// `None` when `token` is outside the vocabulary or a pair would reach `2^32` observations;
    /// the state is then unchanged.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time: at most three table reads and three writes per level.
    pub fn push(&mut self, token: u32) -> Option<()> {
        if token >= self.vocab {
            return None;
        }
        let mask = self.shard_mask;
        let keying = self.keying;
        let order = self.order;
        fold_token(
            &mut self.shards,
            None,
            None,
            mask,
            keying,
            order,
            self.vocab,
            &mut self.ctx,
            token,
        )?;
        self.total = self.total.checked_add(1)?;
        Some(())
    }

    /// Fold every document into the shut shard, in parallel, then freeze the counts.
    ///
    /// Each worker owns one shard and inserts only the entries whose context hashes to it, so two
    /// workers never touch the same table and no count is shared. Every worker walks the whole
    /// stream, which reads 2.2 GB of ids `shards` times — the read is bandwidth, the inserts are
    /// the cost, and the inserts divide exactly.
    ///
    /// Returns `None` if a token is outside the vocabulary; the tables are then partial.
    ///
    /// # Complexity
    ///
    /// `O(tokens · order / shards)` inserts per worker, `O(tokens)` reads.
    #[must_use]
    pub fn fit_parallel(&mut self, docs: &[&[u32]], threads: usize) -> Option<()> {
        if threads <= 1 || self.shards.len() == 1 {
            for &doc in docs {
                self.reset();
                for &token in doc {
                    self.push(token)?;
                }
            }
            self.reset();
            return Some(());
        }
        let total = docs.iter().try_fold(0i64, |sum, doc| {
            sum.checked_add(i64::try_from(doc.len()).ok()?)
        })?;
        // Pre-size every level from the measured distinct-pair law. `FreqMap` grows by doubling
        // into a fresh allocation, so at a billion tokens an un-sized level would need its old
        // and new tables live at once; a sizing estimate that lands in the right power-of-two
        // band removes that peak. The unigram lives in shard 0 only.
        let tokens = u64::try_from(total).ok()?;
        let shards = self.shards.len();
        for shard in &mut self.shards {
            for depth in 1..self.order {
                let pairs = pair_entries(tokens, PAIR_BASE[depth]) * 1.02 / shards as f64;
                let contexts = pair_entries(tokens, PAIR_BASE[depth - 1]) / shards as f64;
                shard[depth].counts = PairTable::with_slots(slots_for(pairs * 8.0 / 7.0));
                // No headroom on the histogram: `FreqMap` rounds the request to a power of two,
                // and 2% over the 2^25 boundary doubles 0.84 GB to 1.68 GB. The law is calibrated
                // at 1.109B and within 1% at 200M, where a miss only grows a 200M-scale table.
                shard[depth].stats = FreqMap::with_capacity(slots_for(contexts));
            }
        }
        self.shards[0][0].counts = PairTable::with_slots(self.vocab as usize);
        let mask = self.shard_mask;
        let keying = self.keying;
        let order = self.order;
        let vocab = self.vocab;
        let failed = std::sync::atomic::AtomicBool::new(false);
        std::thread::scope(|scope| {
            for (index, shard) in self.shards.iter_mut().enumerate() {
                let failed = &failed;
                scope.spawn(move || {
                    let slots = std::slice::from_mut(shard);
                    let mut ctx = KnContext::default();
                    for &doc in docs {
                        ctx.reset();
                        for &token in doc {
                            if token >= vocab {
                                failed.store(true, std::sync::atomic::Ordering::Relaxed);
                                return;
                            }
                            if fold_token(
                                slots,
                                Some(index),
                                None,
                                mask,
                                keying,
                                order,
                                vocab,
                                &mut ctx,
                                token,
                            )
                            .is_none()
                            {
                                failed.store(true, std::sync::atomic::Ordering::Relaxed);
                                return;
                            }
                        }
                    }
                });
            }
        });
        if failed.load(std::sync::atomic::Ordering::Relaxed) {
            return None;
        }
        self.total = total;
        self.reset();
        Some(())
    }

    /// Fold with the deepest level pruned to contexts observed at least `deep_min_total` times.
    ///
    /// Two walks: the first counts each deepest-level context, the second folds every level and
    /// skips a deepest context below the threshold. Levels below the deepest are exact, and the
    /// read is unchanged: a skipped context has no [`ContextStat`], so [`TokenKn::read_view`]
    /// stops at it exactly as at a context whose total is zero.
    ///
    /// The deepest level's discounts come from the retained pairs; the other levels' are exact.
    /// `deep_min_total <= 1` is [`TokenKn::fit_parallel`].
    ///
    /// # Complexity
    ///
    /// Two walks of `O(tokens · order / shards)` inserts per worker over `O(tokens)` reads.
    ///
    /// # Panics
    ///
    /// The pair table panics if a probe exhausts a table past 7/8 load; the sizing law keeps the
    /// load below it, and an estimate that is too small grows the table instead.
    pub fn fit_pruned_parallel(
        &mut self,
        docs: &[&[u32]],
        threads: usize,
        deep_min_total: u32,
    ) -> Option<()> {
        if deep_min_total <= 1 || self.order == 1 {
            return self.fit_parallel(docs, threads);
        }
        let total = docs.iter().try_fold(0i64, |sum, doc| {
            sum.checked_add(i64::try_from(doc.len()).ok()?)
        })?;
        let tokens = u64::try_from(total).ok()?;
        let deepest = self.order - 1;
        let shards = self.shards.len();
        let mask = self.shard_mask;
        let keying = self.keying;
        let order = self.order;
        let vocab = self.vocab;

        // Pass one: the total observations of every deepest-level context.
        let pass_one = std::time::Instant::now();
        let totals = self.count_deep_totals(docs, threads, tokens)?;
        eprintln!(
            "pruned fit: first walk {:.1}s",
            pass_one.elapsed().as_secs_f64()
        );

        // Keep the contexts that passed the threshold. Count them first so every filter table is
        // allocated once at its final size: growing a table while inserting rehashes it at 7/8
        // load, which measured minutes on one core at 200M tokens.
        let started = std::time::Instant::now();
        let mut per_shard = vec![0u64; shards];
        let mut observations: u64 = 0;
        for (shard, table) in totals.iter().enumerate() {
            table.for_each_live(|_key, count| {
                if count >= deep_min_total {
                    per_shard[shard] += 1;
                    observations += u64::from(count);
                }
            });
        }
        let kept: u64 = per_shard.iter().sum();
        let mut filters: Vec<PairTable> = per_shard
            .iter()
            .map(|&count| PairTable::with_slots(slots_for(count as f64 * 8.0 / 7.0 * 1.02)))
            .collect();
        for (shard, table) in totals.iter().enumerate() {
            table.for_each_live(|key, count| {
                if count >= deep_min_total {
                    filters[shard].insert(key, 1);
                }
            });
        }
        drop(totals);
        eprintln!(
            "pruned fit: {kept} contexts at cut {deep_min_total}, {observations} observations, mean {:.1}",
            observations as f64 / kept.max(1) as f64
        );
        eprintln!(
            "pruned fit: filters {:.1}s",
            started.elapsed().as_secs_f64()
        );
        let second = std::time::Instant::now();

        for shard in &mut self.shards {
            for depth in 1..self.order {
                let (pairs, contexts) = if depth == deepest {
                    // The pair count is only known after the second walk; the measured
                    // pairs-per-observation law sizes the table from the first walk's totals.
                    let mean = observations as f64 / kept.max(1) as f64;
                    let pairs = observations as f64 * deep_pair_ratio(mean) / shards as f64;
                    (pairs, kept as f64 / shards as f64)
                } else {
                    (
                        pair_entries(tokens, PAIR_BASE[depth]) * 1.02 / shards as f64,
                        pair_entries(tokens, PAIR_BASE[depth - 1]) / shards as f64,
                    )
                };
                shard[depth].counts = PairTable::with_slots(slots_for(pairs * 8.0 / 7.0));
                shard[depth].stats = FreqMap::with_capacity(slots_for(contexts));
            }
        }
        self.shards[0][0].counts = PairTable::with_slots(self.vocab as usize);

        let prune = Some((filters.as_slice(), deepest));
        if threads <= 1 || shards == 1 {
            fold_docs(
                &mut self.shards,
                None,
                prune,
                mask,
                keying,
                order,
                vocab,
                docs,
            )?;
        } else {
            fold_docs_parallel(&mut self.shards, prune, mask, keying, order, vocab, docs)?;
        }
        self.total = total;
        self.reset();
        eprintln!(
            "pruned fit: second walk done in {:.1}s",
            second.elapsed().as_secs_f64()
        );
        Some(())
    }

    /// Count each deepest-level context's observations into one table per shard.
    fn count_deep_totals(
        &self,
        docs: &[&[u32]],
        threads: usize,
        tokens: u64,
    ) -> Option<Vec<PairTable>> {
        let deepest = self.order - 1;
        let shards = self.shards.len();
        let estimate = pair_entries(tokens, PAIR_BASE[deepest - 1]) * 1.02 / shards as f64;
        let mut totals: Vec<PairTable> = (0..shards)
            .map(|_| PairTable::with_slots(slots_for(estimate * 8.0 / 7.0)))
            .collect();
        if threads <= 1 || shards == 1 {
            count_deep_contexts(
                &mut totals,
                None,
                self.shard_mask,
                self.keying,
                self.order,
                self.vocab,
                deepest,
                docs,
            )?;
        } else {
            count_deep_contexts_parallel(
                &mut totals,
                self.shard_mask,
                self.keying,
                self.order,
                self.vocab,
                deepest,
                docs,
            )?;
        }
        Some(totals)
    }

    /// The deepest level's context-total distribution, without building the fold.
    ///
    /// Returns `(cut, contexts, observations)` for each cut: the deepest-level contexts seen at
    /// least `cut` times and the observations those contexts account for. `observations` is an
    /// upper bound on the merged pair count at that cut and the exact bound on the largest
    /// pruned fit's work. One walk and one table per shard, the same memory as pass one of
    /// [`TokenKn::fit_pruned_parallel`]; the sizing diagnostic for that fit.
    ///
    /// # Complexity
    ///
    /// `O(tokens)` posts per worker, `O(tokens)` wall over `threads` workers; `O(contexts)` space
    /// for the table and `O(contexts · cuts)` for the report scan.
    #[must_use]
    pub fn deepest_context_cuts(
        &self,
        docs: &[&[u32]],
        threads: usize,
        cuts: &[u32],
    ) -> Option<Vec<(u32, u64, u64)>> {
        if self.order == 1 || cuts.is_empty() {
            return None;
        }
        let total = docs.iter().try_fold(0i64, |sum, doc| {
            sum.checked_add(i64::try_from(doc.len()).ok()?)
        })?;
        let totals = self.count_deep_totals(docs, threads, u64::try_from(total).ok()?)?;
        let mut report = vec![(0u32, 0u64, 0u64); cuts.len()];
        for (slot, &cut) in cuts.iter().enumerate() {
            let mut contexts = 0u64;
            let mut observations = 0u64;
            for table in &totals {
                table.for_each_live(|_key, count| {
                    if count >= cut {
                        contexts += 1;
                        observations += u64::from(count);
                    }
                });
            }
            report[slot] = (cut, contexts, observations);
        }
        Some(report)
    }

    /// The interpolated probability of `token` after the fold's own context.
    ///
    /// `None` outside the vocabulary. The distribution over the alphabet sums to one.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time.
    #[must_use]
    pub fn read(&self, token: u32) -> Option<f64> {
        self.read_at(&self.ctx, token)
    }

    /// The interpolated probability of `token` after any context.
    ///
    /// `None` outside the vocabulary. Equal to [`TokenKn::read`] when `ctx` is the fold's own.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time.
    #[must_use]
    pub fn read_at(&self, ctx: &KnContext, token: u32) -> Option<f64> {
        self.read_view(&self.view(ctx), token)
    }

    /// The context constants of `ctx`, for repeated [`TokenKn::read_view`] calls.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time and `O(order)` space.
    #[must_use]
    pub fn view(&self, ctx: &KnContext) -> KnView {
        let depth_max = ctx.filled.min(self.order - 1);
        let keys = ctx.keys(depth_max, self.keying);
        let mut view = KnView {
            keys,
            depth_max,
            ..KnView::default()
        };
        for (depth, &key) in keys.iter().enumerate().take(depth_max + 1).skip(1) {
            let level = &self.shards[shard_of(key, self.shard_mask)][depth];
            view.stat[depth] = level.stats.get(&key).copied().unwrap_or_default();
            view.discount[depth] = level.discount;
        }
        view
    }

    /// The interpolated probability of `token` under a precomputed context view.
    ///
    /// `None` outside the vocabulary. Equal to [`TokenKn::read_at`] for the same context.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time, one count read per context level.
    #[must_use]
    pub fn read_view(&self, view: &KnView, token: u32) -> Option<f64> {
        self.reads_view(view, token)
            .map(|reads| reads[view.depth_max])
    }

    /// The interpolated probability at every depth `0..=order - 1` for one token.
    ///
    /// Entry `d` is the probability after the levels `1..=d` have run, so entry 0 is the unigram
    /// and entry `depth_max` is [`TokenKn::read_view`]. Entries past the deepest observed context
    /// repeat the deepest one. A convex combination of the entries is a distribution over the
    /// alphabet, because each entry is one, which is what makes a fitted depth mixture exact
    /// without a candidate set.
    ///
    /// # Complexity
    ///
    /// `O(order)` expected time, one count read per context level.
    #[must_use]
    pub fn reads_view(&self, view: &KnView, token: u32) -> Option<[f64; MAX_ORDER]> {
        if token >= self.vocab {
            return None;
        }
        let unigram = &self.shards[0][0];
        let count = table_get(&unigram.counts, u64::from(token));
        let mut probability = (f64::from(count) + self.alpha)
            / (self.total as f64 + self.alpha * f64::from(self.vocab));
        let mut reads = [probability; MAX_ORDER];
        let mut deepest = 0usize;
        for (depth, slot) in reads
            .iter_mut()
            .enumerate()
            .take(view.depth_max + 1)
            .skip(1)
        {
            let stat = view.stat[depth];
            if stat.total < self.min_total {
                break;
            }
            let total = f64::from(stat.total);
            let level = &self.shards[shard_of(view.keys[depth], self.shard_mask)][depth];
            let seen = table_get(
                &level.counts,
                entry_key(view.keys[depth], token, self.keying),
            );
            let kept = (f64::from(seen) - level.discount_of(seen)).max(0.0) / total;
            let backoff = (level.discount[0] * f64::from(stat.n1)
                + level.discount[1] * f64::from(stat.n2)
                + level.discount[2] * f64::from(stat.n3))
                / total;
            probability = kept + backoff * probability;
            *slot = probability;
            deepest = depth;
        }
        // A level with no observed context stops the recursion; every deeper entry, including
        // `depth_max` when the stop came early, is the probability of the deepest level reached.
        for entry in reads.iter_mut().skip(deepest + 1) {
            *entry = probability;
        }
        Some(reads)
    }

    /// Replace every level's discount with the three count-of-counts estimates, clipped to
    /// `[0.1, 0.9]`: `D1 = n1/(n1 + 2·n2)`, `D2 = 2·n2/(n2 + 2·n3)`, `D3 = 3·n3/(n3 + 2·n4)`.
    ///
    /// # Complexity
    ///
    /// `O(total live entries)` time.
    pub fn derive_discounts(&mut self) {
        for depth in 1..self.order {
            let mut n = [0u64; 5];
            for shard in &self.shards {
                tally(&shard[depth].counts, &mut n);
            }
            let discounts = estimates(&n);
            for shard in &mut self.shards {
                shard[depth].discount = discounts;
            }
        }
    }

    /// Collapse each level's three discounts to its first: the single-`D` read a compact layout
    /// stores (`backoff = D·distinct/total`).
    ///
    /// Measured identical to the three-discount read at 1.109B tokens; at 200M it is the cost of
    /// dropping the `n1, n2, n3` histogram from the state.
    pub fn collapse_discounts(&mut self) {
        for shard in &mut self.shards {
            for level in &mut shard[1..] {
                level.discount[1] = level.discount[0];
                level.discount[2] = level.discount[0];
            }
        }
    }
}

/// Fold one token into `shards`, skipping every entry whose shard is not `only`.
///
/// Walk `docs` and fold every token, optionally restricted to one shard and one pruned depth.
#[allow(
    clippy::too_many_arguments,
    reason = "the walk is one call per document: shard geometry, keying and the fold's options"
)]
fn fold_docs(
    shards: &mut [Vec<Level>],
    only: Option<usize>,
    prune: Option<(&[PairTable], usize)>,
    mask: usize,
    keying: Keying,
    order: usize,
    vocab: u32,
    docs: &[&[u32]],
) -> Option<()> {
    let mut ctx = KnContext::default();
    for &doc in docs {
        ctx.reset();
        for &token in doc {
            if token >= vocab {
                return None;
            }
            fold_token(
                shards, only, prune, mask, keying, order, vocab, &mut ctx, token,
            )?;
        }
    }
    Some(())
}

/// Run [`count_deep_contexts`] one worker per shard; `None` if any walk refused a token.
#[allow(
    clippy::too_many_arguments,
    reason = "the pass is one call per document: shard geometry, keying and the deepest depth"
)]
fn count_deep_contexts_parallel(
    totals: &mut [PairTable],
    mask: usize,
    keying: Keying,
    order: usize,
    vocab: u32,
    deepest: usize,
    docs: &[&[u32]],
) -> Option<()> {
    let failed = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        for (index, table) in totals.iter_mut().enumerate() {
            let failed = &failed;
            scope.spawn(move || {
                if count_deep_contexts(
                    std::slice::from_mut(table),
                    Some(index),
                    mask,
                    keying,
                    order,
                    vocab,
                    deepest,
                    docs,
                )
                .is_none()
                {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });
    if failed.load(std::sync::atomic::Ordering::Relaxed) {
        None
    } else {
        Some(())
    }
}

/// Run [`fold_docs`] one worker per shard; `None` if any walk refused a token.
#[allow(
    clippy::too_many_arguments,
    reason = "one call per document: shard geometry, keying and the pruned-depth options"
)]
fn fold_docs_parallel(
    shards: &mut [Vec<Level>],
    prune: Option<(&[PairTable], usize)>,
    mask: usize,
    keying: Keying,
    order: usize,
    vocab: u32,
    docs: &[&[u32]],
) -> Option<()> {
    let failed = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        for (index, shard) in shards.iter_mut().enumerate() {
            let failed = &failed;
            scope.spawn(move || {
                if fold_docs(
                    std::slice::from_mut(shard),
                    Some(index),
                    prune,
                    mask,
                    keying,
                    order,
                    vocab,
                    docs,
                )
                .is_none()
                {
                    failed.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });
    if failed.load(std::sync::atomic::Ordering::Relaxed) {
        None
    } else {
        Some(())
    }
}

/// Count the observations of every `deepest`-length context in `docs` into `totals`.
#[allow(
    clippy::too_many_arguments,
    reason = "the pass is one call per document: shard geometry, keying and the deepest depth"
)]
fn count_deep_contexts(
    totals: &mut [PairTable],
    only: Option<usize>,
    mask: usize,
    keying: Keying,
    order: usize,
    vocab: u32,
    deepest: usize,
    docs: &[&[u32]],
) -> Option<()> {
    let mut ctx = KnContext::default();
    for &doc in docs {
        ctx.reset();
        for &token in doc {
            if token >= vocab {
                return None;
            }
            if ctx.filled >= deepest {
                let context = ctx.keys(deepest, keying)[deepest];
                let shard = shard_of(context, mask);
                if only.is_none_or(|index| index == shard) {
                    let local = if only.is_some() { 0 } else { shard };
                    totals[local].insert_or_increment(context);
                }
            }
            ctx.advance(token, order, vocab);
        }
    }
    Some(())
}

/// `None` when a pair would reach `u32::MAX`; nothing is written in that case, because every level's
/// new value is computed before the first write.
#[allow(
    clippy::too_many_arguments,
    reason = "one call per token: the shard geometry, the keying and the context are separate \
              pieces of the fold's state, and naming them here keeps the write path one function"
)]
fn fold_token(
    shards: &mut [Vec<Level>],
    only: Option<usize>,
    prune: Option<(&[PairTable], usize)>,
    mask: usize,
    keying: Keying,
    order: usize,
    vocab: u32,
    ctx: &mut KnContext,
    token: u32,
) -> Option<()> {
    let depth_max = ctx.filled.min(order - 1);
    let contexts = ctx.keys(depth_max, keying);
    // The plan is a fixed array: a heap allocation per token would dominate the fold.
    let mut plan = [Pending::default(); MAX_ORDER];
    for (depth, slot) in plan.iter_mut().enumerate().take(depth_max + 1) {
        let context = contexts[depth];
        let shard = if depth == 0 {
            0
        } else {
            shard_of(context, mask)
        };
        if only.is_some_and(|index| index != shard) {
            *slot = Pending::default();
            continue;
        }
        // A worker owns one shard and passes it as a one-element slice, so the local index is 0;
        // the sequential fold passes every shard and indexes by the shard id.
        let local = if only.is_some() { 0 } else { shard };
        if let Some((filters, depth_pruned)) = prune {
            if depth == depth_pruned && filters[shard].get(context) == 0 {
                *slot = Pending::default();
                continue;
            }
        }
        let key = if depth == 0 {
            u64::from(token)
        } else {
            entry_key(context, token, keying)
        };
        let level = &shards[local][depth];
        let count = table_get(&level.counts, key);
        let mut pending = Pending {
            live: true,
            depth,
            shard: local,
            key,
            context,
            count_next: count.checked_add(1)?,
            stats_next: ContextStat::default(),
        };
        if depth > 0 {
            let stat = level.stats.get(&context).copied().unwrap_or_default();
            pending.stats_next = stat.increment(count)?;
        }
        *slot = pending;
    }
    for pending in plan.iter().take(depth_max + 1).filter(|plan| plan.live) {
        let level = &mut shards[pending.shard][pending.depth];
        level.counts.insert(pending.key, pending.count_next);
        if pending.depth > 0 {
            level.stats.insert(&pending.context, pending.stats_next);
        }
    }
    ctx.advance(token, order, vocab);
    Some(())
}

/// A table read, zero when absent.
#[inline]
fn table_get(map: &PairTable, key: u64) -> u32 {
    map.get(key)
}

/// Add one table's count-of-counts histogram for counts `1..=4` to `n`.
fn tally(map: &PairTable, n: &mut [u64; 5]) {
    map.histogram(n);
}

/// Distinct pairs per token at 1.109B tokens, by context length: bigrams 28.95M/1.109B,
/// trigrams 226.5M/1.109B, and 0.38 for the 4-gram estimate. Index 0 is the distinct unigram.
const PAIR_BASE: [f64; 8] = [0.000_05, 0.026_1, 0.204_3, 0.38, 0.5, 0.6, 0.7, 0.8];

/// Slots to allocate for an estimated entry count, rounded up. The estimate is positive and
/// further from zero than the allocation sizes that matter; the cast is sizing, not a count.
#[allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "the estimate is a positive count, so the sign cannot be lost and the truncation is sub-slot"
)]
fn slots_for(entries: f64) -> usize {
    entries.ceil() as usize
}

/// Distinct deepest-level pairs per observation, as a function of the retained contexts' mean
/// total.
///
/// Measured on `ClimbMix` at 200M tokens: mean 8.7 → 0.52, 14.2 → 0.48, 19.3 → 0.46, 28.8 → 0.435,
/// 37.7 → 0.417. The ratio falls more slowly than `1/sqrt(mean)`, so the law floors at 0.40 and the
/// 1.1 factor covers the scatter. Above mean 20 it over-sizes, which is the safe direction: a
/// rehash at the largest table would double the peak.
fn deep_pair_ratio(mean: f64) -> f64 {
    (1.8 / mean.sqrt()).max(0.40) * 1.1
}

/// The distinct-pair law measured on `ClimbMix`: `entries(t) = c · t^0.746`.
///
/// The exponent fits the measured trigram counts at 200M (63.89M) and 1.109B (226.5M) tokens.
/// It predicts 63.3M at 200M, 1% under, which the 2% headroom in the caller covers.
fn pair_entries(total: u64, base_per_token: f64) -> f64 {
    let tokens = total as f64;
    base_per_token * tokens * (tokens / 1.109e9).powf(-0.254)
}

/// The three discounts from a count-of-counts histogram.
fn estimates(n: &[u64; 5]) -> [f64; 3] {
    if n[1] == 0 {
        return [DEFAULT_DISCOUNT; 3];
    }
    [
        ratio(n[1], n[1] + 2 * n[2], 0.9),
        ratio(2 * n[2], n[2] + 2 * n[3], 0.9),
        ratio(3 * n[3], n[3] + 2 * n[4], 0.9),
    ]
}

/// `numerator/denominator` in `[0.1, ceiling]`, falling back to the default when empty.
fn ratio(numerator: u64, denominator: u64, ceiling: f64) -> f64 {
    if denominator == 0 {
        return DEFAULT_DISCOUNT;
    }
    (numerator as f64 / denominator as f64).clamp(0.1, ceiling)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fold(order: usize, tokens: &[u32]) -> TokenKn {
        let mut model = TokenKn::new(order, 8).expect("in range");
        for &token in tokens {
            model.push(token).expect("in range");
        }
        model
    }

    #[test]
    fn a_count_table_keeps_every_key_across_growth() {
        let mut table = PairTable::with_slots(16);
        for key in 0..5000u64 {
            table.insert(
                key.wrapping_mul(0x9E37_79B9_7F4A_7C15),
                u32::try_from(key).unwrap() + 1,
            );
        }
        assert_eq!(table.len(), 5000);
        for key in 0..5000u64 {
            let stored = key.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            assert_eq!(table.get(stored), u32::try_from(key).unwrap() + 1, "{key}");
        }
        assert_eq!(table.get(0xDEAD_BEEF), 0);
    }

    #[test]
    fn a_count_table_keeps_the_load_below_seven_eighths() {
        let mut table = PairTable::with_slots(16);
        for key in 0..1000u64 {
            table.insert(key, 1);
            assert!(table.len() * 8 <= table.keys.len() * 7);
        }
        assert_eq!(table.len(), 1000);
    }

    #[test]
    fn a_pruned_fit_matches_the_exact_fit_when_every_context_survives() {
        // A 5-cycle makes every context's total far above the threshold, so a pruned fit keeps
        // the whole table and a global read cut changes nothing: the two models must agree
        // exactly, table length and every read.
        let doc: Vec<u32> = (0..240u32).map(|i| i % 5).collect();
        let docs: Vec<&[u32]> = vec![doc.as_slice()];
        let mut exact = TokenKn::new(4, 8).expect("in range");
        exact.fit_parallel(&docs, 1).expect("token in range");
        exact.derive_discounts();
        exact.set_min_total(3);
        let mut pruned = TokenKn::new(4, 8).expect("in range");
        pruned
            .fit_pruned_parallel(&docs, 1, 3)
            .expect("token in range");
        pruned.derive_discounts();
        assert_eq!(exact.table_len(), pruned.table_len());
        let mut ctx = KnContext::default();
        for &token in &[0u32, 1, 2, 3] {
            ctx.advance(token, 4, 8);
        }
        for token in 0..8 {
            assert_eq!(
                exact.read_at(&ctx, token),
                pruned.read_at(&ctx, token),
                "{token}"
            );
        }
    }

    #[test]
    fn a_pruned_fit_drops_the_singleton_deepest_context() {
        let doc = vec![
            1u32, 2, 3, 4, 5, 6, 7, 8, 5, 6, 7, 9, 5, 6, 7, 8, 5, 6, 7, 10,
        ];
        let docs: Vec<&[u32]> = vec![doc.as_slice()];
        let mut exact = TokenKn::new(4, 16).expect("in range");
        exact.fit_parallel(&docs, 1).expect("token in range");
        let mut pruned = TokenKn::new(4, 16).expect("in range");
        pruned
            .fit_pruned_parallel(&docs, 1, 2)
            .expect("token in range");
        let exact_deep = exact.level_stats(3).expect("level exists");
        let pruned_deep = pruned.level_stats(3).expect("level exists");
        assert_eq!(exact_deep.contexts, 11);
        assert_eq!(pruned_deep.contexts, 4);
        assert_eq!(pruned_deep.pairs, 6);
        // Levels above the deepest are untouched: every 2-gram context stays.
        let exact_mid = exact.level_stats(2).expect("level exists");
        let pruned_mid = pruned.level_stats(2).expect("level exists");
        assert_eq!(exact_mid.contexts, pruned_mid.contexts);
        assert_eq!(exact_mid.pairs, pruned_mid.pairs);
    }

    #[test]
    fn the_deepest_context_cuts_count_observations() {
        let doc = vec![
            1u32, 2, 3, 4, 5, 6, 7, 8, 5, 6, 7, 9, 5, 6, 7, 8, 5, 6, 7, 10,
        ];
        let docs: Vec<&[u32]> = vec![doc.as_slice()];
        let model = TokenKn::new(4, 16).expect("in range");
        let report = model
            .deepest_context_cuts(&docs, 1, &[2, 3])
            .expect("token in range");
        // 18 trigrams, 12 distinct: (5,6,7) four times, three others twice, the rest once.
        assert_eq!(report[0], (2, 4, 10));
        assert_eq!(report[1], (3, 1, 4));
    }

    #[test]
    fn a_sharded_pruned_fit_matches_the_sequential_one() {
        let first: Vec<u32> = (0..240u32).map(|i| i % 5).collect();
        let second: Vec<u32> = (0..90u32).map(|i| i % 3).collect();
        let docs: Vec<&[u32]> = vec![first.as_slice(), second.as_slice()];
        let mut sequential =
            TokenKn::with_shards(4, 8, DEFAULT_ALPHA, DEFAULT_DISCOUNT, 4).expect("in range");
        sequential
            .fit_pruned_parallel(&docs, 1, 2)
            .expect("token in range");
        sequential.derive_discounts();
        let mut parallel =
            TokenKn::with_shards(4, 8, DEFAULT_ALPHA, DEFAULT_DISCOUNT, 4).expect("in range");
        parallel
            .fit_pruned_parallel(&docs, 4, 2)
            .expect("token in range");
        parallel.derive_discounts();
        assert_eq!(sequential.table_len(), parallel.table_len());
        assert_eq!(
            sequential.level_stats(3).map(|s| (s.contexts, s.pairs)),
            parallel.level_stats(3).map(|s| (s.contexts, s.pairs))
        );
        let mut ctx = KnContext::default();
        for &token in &[0u32, 1, 2, 3] {
            ctx.advance(token, 4, 8);
        }
        for token in 0..8 {
            assert_eq!(
                sequential.read_at(&ctx, token),
                parallel.read_at(&ctx, token),
                "{token}"
            );
        }
    }

    /// Sum the read over the whole alphabet at one fixed context.
    fn mass(model: &TokenKn) -> f64 {
        (0..model.vocab())
            .map(|token| model.read(token).unwrap())
            .sum()
    }

    #[test]
    fn the_order_one_read_equals_the_add_one_unigram() {
        let model = fold(1, &[0, 1, 1, 2, 1]);
        let total = 5.0;
        for (token, count) in [(0, 1.0), (1, 3.0), (2, 1.0), (3, 0.0)] {
            let expected = (count + DEFAULT_ALPHA) / (total + DEFAULT_ALPHA * 8.0);
            let read = model.read(token).expect("in range");
            assert!(
                (read - expected).abs() < 1e-12,
                "{token}: {read} != {expected}"
            );
        }
    }

    #[test]
    fn the_read_sums_to_one_over_the_alphabet() {
        let model = fold(3, &[0, 1, 2, 3, 0, 1, 2, 1, 0, 2]);
        assert_eq!(model.vocab(), 8);
        assert!((mass(&model) - 1.0).abs() < 1e-9, "{}", mass(&model));
    }

    #[test]
    fn a_seen_context_moves_mass_to_its_successor() {
        // After `0 1`, only `2` was seen; the bigram must put more mass on `2` than the unigram
        // would, and still leave some on the other tokens.
        let mut model = fold(2, &[0, 1, 2, 0, 1, 2, 3, 0, 1, 2]);
        model.derive_discounts();
        let conditioned = model.read(2).unwrap();
        let other = model.read(3).unwrap();
        assert!(conditioned > other, "{conditioned} <= {other}");
        assert!((mass(&model) - 1.0).abs() < 1e-9, "{}", mass(&model));
    }

    #[test]
    fn a_stopped_recursion_repeats_the_deepest_level() {
        // After `1 2 3 1` the context is `3 1`: the bigram `1 -> 2` exists, the trigram `3 1 -> 2`
        // does not. The read must stop at the bigram and every deeper entry must repeat it, not
        // fall back to the unigram.
        let model = fold(3, &[1, 2, 3, 1]);
        let view = model.view(model.context());
        let reads = model.reads_view(&view, 2).expect("in range");
        assert!(reads[1] > reads[0], "{} <= {}", reads[1], reads[0]);
        assert_eq!(reads[2].to_bits(), reads[1].to_bits());
        assert_eq!(reads[3].to_bits(), reads[1].to_bits());
        assert_eq!(
            reads[2].to_bits(),
            model.read(2).expect("in range").to_bits()
        );
    }

    #[test]
    fn a_document_reset_keeps_the_unigram_and_drops_the_long_context() {
        // The fold has just consumed `4 5 6 5 6`, so its context is `5 6`, whose one successor
        // is 5. A read before the reset therefore sees that level's backoff mass and a read after
        // it does not; pushing the final 4 would advance the context past the level under test.
        let mut model = fold(3, &[4, 5, 6, 5, 6]);
        let before = model.read(4).unwrap();
        model.reset();
        assert_eq!(model.context_len(), 0);
        // The unigram read at an empty context is the add-one base; it cannot be the conditioned
        // read, because the trigram context `5 6` no longer applies.
        let after = model.read(4).unwrap();
        assert!((before - after).abs() > 1e-9, "{before} == {after}");
        assert_eq!(model.table_len()[0], 3);
    }

    #[test]
    fn read_at_a_copied_context_matches_the_fold_read() {
        let model = fold(3, &[0, 1, 2, 3, 1, 2, 3, 0]);
        let ctx = *model.context();
        for token in 0..4 {
            assert_eq!(model.read(token), model.read_at(&ctx, token));
        }
    }

    #[test]
    fn advance_moves_the_context_without_changing_counts() {
        let mut model = fold(2, &[0, 1, 2]);
        let counts = model.table_len();
        model.advance(3);
        assert_eq!(model.table_len(), counts);
        assert_eq!(model.context_len(), 1);
    }

    #[test]
    fn a_token_outside_the_alphabet_is_refused_and_leaves_the_state() {
        let mut model = fold(2, &[0, 1]);
        let before = model.table_len();
        assert!(model.push(8).is_none());
        assert_eq!(model.table_len(), before);
        assert!(model.read(8).is_none());
    }

    #[test]
    fn three_distinct_discounts_still_sum_to_one() {
        // One context `0` with successors seen 1, 2 and 4 times: D1, D2 and D3+ all apply. The
        // backoff mass `B(h)/N(h)` is what the discounts remove, so the read stays normalised
        // without clipping; `D1·n1 + D2·n2 + D3·n3` is exactly that mass.
        let mut model = fold(2, &[0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 3, 0, 3]);
        model.derive_discounts();
        let d = model.discounts(1).expect("bigram level");
        assert!(
            (d[0] - d[1]).abs() > 1e-9,
            "discounts did not separate: {d:?}"
        );
        assert!((mass(&model) - 1.0).abs() < 1e-9, "{}", mass(&model));
    }

    #[test]
    fn a_second_observation_moves_a_successor_from_n1_to_n2() {
        let model = fold(2, &[0, 1, 0, 1]);
        let stat = model.shards[0][1]
            .stats
            .get(&0)
            .copied()
            .expect("context 0");
        assert_eq!((stat.n1, stat.n2, stat.n3, stat.total), (0, 1, 0, 2));
    }

    #[test]
    fn derive_discounts_stays_in_the_clip() {
        let mut model = fold(3, &[0, 1, 2, 0, 1, 2, 3, 3, 3]);
        model.derive_discounts();
        for depth in 1..3 {
            let discounts = model.discounts(depth).expect("level");
            for discount in discounts {
                assert!((0.1..=0.9).contains(&discount), "{discount}");
            }
        }
    }

    #[test]
    fn order_four_packs_a_three_token_context() {
        let model = fold(4, &[0, 1, 2, 3, 0, 1, 2, 3]);
        assert_eq!(model.context_len(), 3);
        assert_eq!(model.table_len()[3], 4);
        assert!((mass(&model) - 1.0).abs() < 1e-9, "{}", mass(&model));
    }

    #[test]
    fn a_min_total_skips_singleton_contexts_and_level_stats_count_them() {
        // `0 1 0 1`: context `0` was seen twice with successor 1; context `1` was seen once with
        // successor 0. The fold ends on context `1`, so the read of 0 is a singleton context.
        let mut model = fold(2, &[0, 1, 0, 1]);
        let stats = model.level_stats(1).expect("bigram level");
        assert_eq!(
            (
                stats.contexts,
                stats.pairs,
                stats.once,
                stats.twice,
                stats.repeated_pairs
            ),
            (2, 2, 1, 1, 1)
        );
        let conditioned = model.read(0).expect("in range");
        model.set_min_total(2);
        let unigram = {
            let mut empty = model.clone();
            empty.reset();
            empty.read(0).expect("in range")
        };
        assert_eq!(
            model.read(0).expect("in range").to_bits(),
            unigram.to_bits()
        );
        assert!(conditioned > unigram, "{conditioned} <= {unigram}");
    }

    #[test]
    fn the_view_read_matches_the_context_read() {
        let model = fold(3, &[0, 1, 2, 3, 1, 2, 3, 0, 2, 1, 3, 3, 2]);
        let ctx = *model.context();
        let view = model.view(&ctx);
        for token in 0..model.vocab() {
            assert_eq!(
                model.read_at(&ctx, token),
                model.read_view(&view, token),
                "token {token}"
            );
        }
    }

    #[test]
    fn the_domain_is_enforced() {
        assert!(TokenKn::new(0, 8).is_none());
        assert!(TokenKn::new(9, 8).is_none());
        assert!(TokenKn::new(2, 0).is_none());
        assert!(TokenKn::new(4, 65536).is_some(), "16 bits x 4 = 64");
        assert!(TokenKn::new(5, 65536).is_some(), "16 bits x 5 > 64, hashed");
        assert!(TokenKn::new(3, 151_646).is_some(), "18 bits x 3 = 54");
        assert!(
            TokenKn::new(4, 151_646).is_some(),
            "18 bits x 4 > 64, hashed"
        );
        assert!(!TokenKn::new(4, 65536).expect("in range").is_hashed());
        assert!(TokenKn::new(5, 65536).expect("in range").is_hashed());
    }

    #[test]
    fn a_hashed_order_separates_contexts_and_stays_normalised() {
        // Five-symbol contexts over an 18-bit alphabet exceed the packing budget, so this order
        // is only reachable through the rolling mix. Two different contexts must give different
        // reads, and the read must still sum to one over the alphabet.
        // The read is taken at the history `1 2 3 4 5`, which exists before the sixth symbol is
        // pushed; a read after the push would sit at `2 3 4 5 9` and test nothing.
        let mut model = TokenKn::new(6, 151_646).expect("hashed");
        assert!(model.is_hashed());
        for token in [1u32, 2, 3, 4, 5, 9, 1, 2, 3, 4, 5, 9] {
            model.push(token).expect("in range");
        }
        let mut other = TokenKn::new(6, 151_646).expect("hashed");
        for token in [1u32, 2, 3, 4, 5, 8, 1, 2, 3, 4, 5, 9] {
            other.push(token).expect("in range");
        }
        let mut ctx = KnContext::default();
        for token in [1u32, 2, 3, 4, 5] {
            ctx.advance(token, 6, 151_646);
        }
        let after_six = model.read_at(&ctx, 9).expect("in range");
        let after_seven = other.read_at(&ctx, 9).expect("in range");
        assert!(after_six > after_seven, "{after_six} <= {after_seven}");
        let mass: f64 = (0..151_646)
            .map(|t| model.read_at(&ctx, t).expect("in range"))
            .sum();
        assert!((mass - 1.0).abs() < 1e-6, "{mass}");
    }

    #[test]
    fn an_eighteen_bit_alphabet_packs_three_symbols() {
        let mut model = TokenKn::new(3, 151_646).expect("in range");
        assert_eq!(model.symbol_bits(), 18);
        for token in [0, 1, 100_000, 151_645, 0, 151_645] {
            model.push(token).expect("in range");
        }
        assert_eq!(model.context_len(), 2);
        let mass: f64 = (0..151_646).map(|token| model.read(token).unwrap()).sum();
        assert!((mass - 1.0).abs() < 1e-6, "{mass}");
    }
}
