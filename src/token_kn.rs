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
//! count that would leave `i64`. The key is exact packing when `order · bits ≤ 64`, with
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
    fn increment(self, count: i64) -> Option<Self> {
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

/// One context length: `counts` keyed by context-symbol, and the successor histogram keyed by
/// context alone.
#[derive(Clone, Debug)]
struct Level {
    counts: FreqMap<u64, i64>,
    stats: FreqMap<u64, ContextStat>,
    discount: [f64; 3],
}

impl Level {
    fn new(discount: f64) -> Self {
        Self {
            counts: FreqMap::with_capacity(8),
            stats: FreqMap::with_capacity(8),
            discount: [discount; 3],
        }
    }

    /// The discount of a successor with `count` observations: `D1`, `D2` or `D3+`.
    fn discount_of(&self, count: i64) -> f64 {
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
    count_next: i64,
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
    /// `None` when `token` is outside the vocabulary or a count would leave `i64`; the state is
    /// then unchanged.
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
        let mut probability =
            (count as f64 + self.alpha) / (self.total as f64 + self.alpha * f64::from(self.vocab));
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
            let kept = (seen as f64 - level.discount_of(seen)).max(0.0) / total;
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
/// `None` when a count would leave `i64`; nothing is written in that case, because every level's
/// new value is computed before the first write.
#[allow(
    clippy::too_many_arguments,
    reason = "one call per token: the shard geometry, the keying and the context are separate \
              pieces of the fold's state, and naming them here keeps the write path one function"
)]
fn fold_token(
    shards: &mut [Vec<Level>],
    only: Option<usize>,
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
        level.counts.insert(&pending.key, pending.count_next);
        if pending.depth > 0 {
            level.stats.insert(&pending.context, pending.stats_next);
        }
    }
    ctx.advance(token, order, vocab);
    Some(())
}

/// A table read, zero when absent.
#[inline]
fn table_get(map: &FreqMap<u64, i64>, key: u64) -> i64 {
    map.get(&key).copied().unwrap_or(0)
}

/// Add one map's count-of-counts histogram for counts `1..=4` to `n`.
fn tally(map: &FreqMap<u64, i64>, n: &mut [u64; 5]) {
    for &count in map.values() {
        if let Ok(slot) = usize::try_from(count) {
            if (1..=4).contains(&slot) {
                n[slot] += 1;
            }
        }
    }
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
