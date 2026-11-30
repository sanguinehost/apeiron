//! Prompt-selected story plans: a retrieved story opening followed by a cursor.
//!
//! The exact table and the suffix read condition on the last few tokens, so at the `Assistant:`
//! boundary every prompt shares one row and the continuation is generic. This module supplies the
//! missing prompt-level state: the openings of the training stories whose prompts are nearest to
//! this one, with a cursor per story. At each token the expert puts its mass on the stories' next
//! tokens, weighted by retrieval rank; a story whose next token is not sampled re-syncs on the last
//! four output tokens, and a story that cannot re-sync is dropped from the mixture.
//!
//! The expert is a proper distribution: `(held + alpha * base) / (mass + alpha)`, where `held` is
//! the rank weight of the plans whose cursor points at the token and `mass` is the live weight.
//! When every plan is dropped the expert is the base distribution, so it cannot contribute a
//! token the base rules out.
//!
//! # Complexity
//!
//! `fit` is `O(k * span)` time and space for `k` retrieved stories and a plan span of `span`
//! tokens. `prob` is `O(k)` time; `observe` is `O(k * span * 4)` time and `O(1)` space, one call
//! per generated token.

use crate::*;

/// True when the token's bytes spell a determiner.
///
/// # Complexity
///
/// `O(word)` time and `O(1)` space.
pub(crate) fn determiner_bytes(bytes: &[u8]) -> bool {
    let word = bytes.strip_prefix(b" ").unwrap_or(bytes);
    let lower = word.to_ascii_lowercase();
    matches!(
        lower.as_slice(),
        b"a" | b"an"
            | b"the"
            | b"this"
            | b"that"
            | b"these"
            | b"those"
            | b"my"
            | b"your"
            | b"his"
            | b"her"
            | b"its"
            | b"our"
            | b"their"
            | b"some"
            | b"any"
            | b"every"
            | b"no"
            | b"another"
            | b"each"
    )
}

/// True when the token's bytes end a sentence.
///
/// # Complexity
///
/// `O(word)` time and `O(1)` space.
pub(crate) fn ends_sentence(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .rev()
        .find(|byte| !byte.is_ascii_whitespace() && **byte != b'"' && **byte != b'\'')
        .is_some_and(|byte| matches!(byte, b'.' | b'!' | b'?' | b'\n'))
}

/// The word starting at `at`, as its tokenizer pieces. A word starts at a token that begins with
/// a space (or the plan start) and ends before the next token that begins with a space.
///
/// # Complexity
///
/// `O(word)` time and space.
fn word_at(tokens: &[u32], at: usize, token_bytes: &[Vec<u8>]) -> Vec<u32> {
    let bytes = |token: u32| {
        token_bytes
            .get(token as usize)
            .map_or([].as_slice(), Vec::as_slice)
    };
    if at >= tokens.len() || !bytes(tokens[at]).starts_with(b" ") && at > 0 {
        return Vec::new();
    }
    let mut word = vec![tokens[at]];
    let mut j = at + 1;
    while j < tokens.len() {
        let next = bytes(tokens[j]);
        if next.starts_with(b" ") || next.is_empty() || !next[0].is_ascii_alphabetic() {
            break;
        }
        word.push(tokens[j]);
        j += 1;
    }
    word
}

/// True when the token's bytes spell a word that starts with a letter and is long enough to carry
/// content.
///
/// # Complexity
///
/// `O(word)` time and `O(1)` space.
fn content_like(bytes: &[u8]) -> bool {
    let word = bytes.strip_prefix(b" ").unwrap_or(bytes);
    word.len() >= 3 && word.first().is_some_and(u8::is_ascii_alphabetic)
}

/// Consecutive misses a plan survives before it is dropped. Eight is longer than a local clause
/// the base may insert and shorter than a topic change.
pub(crate) const STORY_STALL: usize = 8;

/// One retrieved story opening and the cursor that follows it.
pub(crate) struct StoryPlan {
    pub(crate) tokens: Vec<u32>,
    pub(crate) pos: usize,
    pub(crate) weight: f64,
    pub(crate) alive: bool,
    /// Consecutive tokens the plan did not predict and could not re-sync on. A bounded stall
    /// lets the base insert a local word without discarding the story backbone.
    pub(crate) miss: usize,
    /// The next token the noun-slot read may inject, `0..=tokens.len()`.
    pub(crate) content_pos: usize,
}

/// One clause of a retrieved plan: a token span ending at a punctuation token.
///
/// Clauses are the stitch's unit. A clause is a local syntactic span the corpus wrote as one
/// piece, so emitting it verbatim is grammatical; stitches between clauses are where the exact
/// row chooses.
pub(crate) struct StitchClause {
    pub(crate) plan: usize,
    pub(crate) tokens: Vec<u32>,
}

/// The prompt-selected plans, in retrieval-rank order.
#[allow(clippy::struct_excessive_bools)]
pub(crate) struct StoryRead {
    pub(crate) plans: Vec<StoryPlan>,
    pub(crate) mass: f64,
    /// The content tilt's strength. Zero is the cursor expert; positive switches the expert to
    /// the exact row reweighted toward the plans' upcoming content.
    pub(crate) beta: f64,
    /// Tokens of plan content the tilt reads ahead of the schedule position.
    pub(crate) window: usize,
    /// Inject one plan content word at a determiner slot, where the exact row expects a noun.
    pub(crate) slot: bool,
    /// Emit retrieved clauses stitched at punctuation boundaries, gated by the exact row.
    pub(crate) stitch: bool,
    /// The clause pool, in retrieval-rank then stream order.
    pub(crate) clauses: Vec<StitchClause>,
    pub(crate) used: Vec<bool>,
    pub(crate) current: Option<usize>,
    pub(crate) pos: usize,
    pub(crate) last_plan: usize,
    pub(crate) run_words: usize,
    /// Noun-phrase heads of each plan, in plan order: `(plan, word tokens)`.
    pub(crate) anchors: Vec<(usize, Vec<u32>)>,
    /// The next anchor the noun-slot read may inject.
    pub(crate) anchor_pos: usize,
    /// The word tokens of the anchor being injected and the next one to force.
    pub(crate) active: Vec<u32>,
    pub(crate) active_at: usize,
    /// Switch the expert to the noun-slot anchor read.
    pub(crate) anchor: bool,
    /// Sentence openers of each plan, in plan order: `(plan, opening tokens)`.
    pub(crate) openers: Vec<(usize, Vec<u32>)>,
    /// The next sentence opener the read may force.
    pub(crate) opener_pos: usize,
    /// Switch the expert to the plan sentence-opener read.
    pub(crate) opener: bool,
}

impl StoryRead {
    /// Build the plans from the top-`k` retrieved stories. `span` bounds the opening length;
    /// a shorter story ends at its document boundary.
    ///
    /// # Complexity
    ///
    /// `O(k * span)` time and space.
    pub(crate) fn fit(
        index: &RetrievalIndex,
        ranges: &[(usize, usize)],
        stream: &[u32],
        docs: &[usize],
        span: usize,
    ) -> Option<Self> {
        let mut plans = Vec::with_capacity(docs.len());
        let mut mass = 0.0f64;
        for (rank, &doc) in docs.iter().enumerate() {
            let (start, end) = *ranges.get(doc)?;
            let offset = *index.story.get(doc)? as usize;
            if offset == 0 {
                continue;
            }
            let base = start.checked_add(offset)?;
            let stop = base.saturating_add(span).min(end);
            if stop <= base {
                continue;
            }
            let tokens: Vec<u32> = stream[base..stop]
                .iter()
                .copied()
                .filter(|&token| token != u32::MAX)
                .collect();
            if tokens.is_empty() {
                continue;
            }
            // Rank decay: the nearest prompt's opening is the most likely and the far ones are
            // alternatives the cursor can still recover.
            let weight = 1.0 / (rank as f64 + 1.0);
            mass += weight;
            plans.push(StoryPlan {
                tokens,
                pos: 0,
                weight,
                alive: true,
                miss: 0,
                content_pos: 0,
            });
        }
        (!plans.is_empty()).then_some(Self {
            plans,
            mass,
            beta: 0.0,
            window: 0,
            slot: false,
            stitch: false,
            clauses: Vec::new(),
            used: Vec::new(),
            current: None,
            pos: 0,
            last_plan: 0,
            run_words: 0,
            anchors: Vec::new(),
            anchor_pos: 0,
            active: Vec::new(),
            active_at: 0,
            anchor: false,
            openers: Vec::new(),
            opener_pos: 0,
            opener: false,
        })
    }

    /// Switch the expert to the content tilt: the exact row is reweighted by the plans' upcoming
    /// window, so the plan proposes content and the row's support disposes.
    ///
    /// # Complexity
    ///
    /// `O(1)` time and space.
    pub(crate) fn with_content(mut self, beta: f64, window: usize) -> Self {
        self.beta = beta;
        self.window = window;
        self
    }

    /// Switch the expert to the sentence-opener read: at each output sentence start the plan
    /// supplies the opening `len` tokens and the exact row writes the rest of the sentence.
    ///
    /// The opener is the plan's sentence opening as the tokenizer wrote it, cut before the first
    /// sentence-ending token and dropped when it is shorter than two tokens. The read therefore
    /// forces at most `len` tokens per sentence, and every other token is the row's.
    ///
    /// # Complexity
    ///
    /// `O(k · span)` time and space.
    pub(crate) fn with_opener(mut self, token_bytes: &[Vec<u8>], len: usize) -> Self {
        self.opener = true;
        let mut openers = Vec::new();
        for (plan_index, plan) in self.plans.iter().enumerate() {
            let bytes = |token: u32| {
                token_bytes
                    .get(token as usize)
                    .map_or([].as_slice(), Vec::as_slice)
            };
            let mut start = 0usize;
            for at in 0..plan.tokens.len() {
                if !ends_sentence(bytes(plan.tokens[at])) {
                    continue;
                }
                let stop = (start + len).min(at + 1);
                if stop.saturating_sub(start) >= 2 {
                    openers.push((plan_index, plan.tokens[start..stop].to_vec()));
                }
                start = at + 1;
            }
            // A final sentence without punctuation is still an opening the plan wrote.
            if start < plan.tokens.len() {
                let stop = (start + len).min(plan.tokens.len());
                if stop.saturating_sub(start) >= 2 {
                    openers.push((plan_index, plan.tokens[start..stop].to_vec()));
                }
            }
        }
        if std::env::var_os("APEIRON_ANCHOR_TRACE").is_some() {
            println!(
                "story openers: {} over {} plans",
                openers.len(),
                self.plans.len()
            );
        }
        self.openers = openers;
        self
    }

    /// The next token of the opener being forced, or the next opener's first token.
    ///
    /// `at_boundary` says the output has just ended a sentence, so a new sentence may open. The
    /// first token of an opener must be in the row's support; the rest of the opening is forced
    /// with it. A plan with no supported opener hands over to the next plan.
    ///
    /// # Complexity
    ///
    /// `O(openers)` time and `O(1)` space.
    pub(crate) fn opener_word(
        &mut self,
        at_boundary: bool,
        supported: impl Fn(u32) -> bool,
    ) -> Option<u32> {
        if !self.opener {
            return None;
        }
        if self.active_at < self.active.len() {
            let token = self.active[self.active_at];
            self.active_at += 1;
            return Some(token);
        }
        if !at_boundary {
            return None;
        }
        while let Some((owner, opening)) = self.openers.get(self.opener_pos) {
            let owner = *owner;
            let opening = opening.clone();
            self.opener_pos += 1;
            if !self.plans.get(owner).is_some_and(|plan| plan.alive) {
                continue;
            }
            if !supported(opening[0]) {
                continue;
            }
            if std::env::var_os("APEIRON_ANCHOR_TRACE").is_some() {
                println!("opener force: plan {owner} tokens {opening:?}");
            }
            self.active = opening;
            self.active_at = 1;
            return Some(self.active[0]);
        }
        None
    }

    /// Switch the expert to the noun-slot read: at a determiner the plan supplies a content word
    /// the exact row already holds as a successor.
    ///
    /// # Complexity
    ///
    /// `O(1)` time and space.
    pub(crate) fn with_slot(mut self) -> Self {
        self.slot = true;
        self
    }

    /// Switch the expert to the noun-slot anchor read and collect each plan's noun phrases.
    ///
    /// An anchor is the word after a determiner in the plan, with its tokenizer pieces kept
    /// together. The plan names the noun and the exact row has already chosen the slot. The
    /// anchor sequence is the plan's content order; the row writes every other token.
    ///
    /// # Complexity
    ///
    /// `O(k · span)` time and space.
    pub(crate) fn with_anchor(mut self, token_bytes: &[Vec<u8>]) -> Self {
        self.anchor = true;
        let mut anchors = Vec::new();
        for (plan_index, plan) in self.plans.iter().enumerate() {
            let bytes = |token: u32| {
                token_bytes
                    .get(token as usize)
                    .map_or([].as_slice(), Vec::as_slice)
            };
            let mut at = 0usize;
            while at < plan.tokens.len() {
                if at > 0 && !bytes(plan.tokens[at]).starts_with(b" ") {
                    at += 1;
                    continue;
                }
                let word = word_at(&plan.tokens, at, token_bytes);
                let step = word.len().max(1);
                let prev = at.checked_sub(1).and_then(|index| plan.tokens.get(index));
                let ok = !word.is_empty()
                    && prev.is_some_and(|&token| determiner_bytes(bytes(token)))
                    && content_like(bytes(word[0]));
                if ok {
                    anchors.push((plan_index, word));
                }
                at += step;
            }
        }
        if std::env::var_os("APEIRON_ANCHOR_TRACE").is_some() {
            println!(
                "story anchors: {} over {} plans",
                anchors.len(),
                self.plans.len()
            );
        }
        self.anchors = anchors;
        self
    }

    /// True while an anchor word is being injected.
    #[must_use]
    pub(crate) fn anchoring(&self) -> bool {
        self.active_at < self.active.len()
    }

    /// The next token of the anchor word, or the next supported anchor's first token.
    ///
    /// `at_slot` says the exact row has just written a determiner, so a new anchor may open. The
    /// first token of a new anchor must be in the row's support; the remaining pieces of the word
    /// are forced with it. A plan with no supported anchor hands over to the next plan.
    ///
    /// # Complexity
    ///
    /// `O(anchors)` time and `O(1)` space.
    pub(crate) fn anchor_word(
        &mut self,
        at_slot: bool,
        supported: impl Fn(u32) -> bool,
    ) -> Option<u32> {
        if !self.anchor {
            return None;
        }
        if self.active_at < self.active.len() {
            let token = self.active[self.active_at];
            self.active_at += 1;
            return Some(token);
        }
        if !at_slot {
            return None;
        }
        while let Some((owner, word)) = self.anchors.get(self.anchor_pos) {
            let owner = *owner;
            let word = word.clone();
            self.anchor_pos += 1;
            if !self.plans.get(owner).is_some_and(|plan| plan.alive) {
                continue;
            }
            if !supported(word[0]) {
                continue;
            }
            if std::env::var_os("APEIRON_ANCHOR_TRACE").is_some() {
                println!(
                    "anchor inject: plan {} word {} tokens {:?}",
                    owner, word[0], word
                );
            }
            self.active = word;
            self.active_at = 1;
            return Some(self.active[0]);
        }
        None
    }

    /// The next plan content word the current exact row holds as a successor.
    ///
    /// This is a hard proposal at a determiner slot: the plan names the noun, the row decides
    /// whether it is a possible successor and the following tokens. A plan with no supported
    /// content word contributes nothing, so the row's support is never widened.
    ///
    /// # Complexity
    ///
    /// `O(k · span)` time and `O(1)` space for `k` live plans of span tokens.
    pub(crate) fn slot_word(
        &mut self,
        supported: impl Fn(u32) -> bool,
        content: &[bool],
    ) -> Option<u32> {
        if !self.slot {
            return None;
        }
        for plan in &mut self.plans {
            if !plan.alive {
                continue;
            }
            for (offset, &token) in plan.tokens.iter().enumerate().skip(plan.content_pos) {
                if content.get(token as usize).copied().unwrap_or(false) && supported(token) {
                    plan.content_pos = offset + 1;
                    return Some(token);
                }
            }
        }
        None
    }

    /// Build the clause pool from the plans and switch the expert to the stitch.
    ///
    /// A clause ends at a token whose bytes end in sentence or clause punctuation, so the span is
    /// a piece the corpus wrote whole. Clauses shorter than three tokens carry no content and
    /// longer than fourteen would be a verbatim run on their own; both are dropped. The stitch
    /// therefore cannot emit a run as long as the copy falsifier's sixteen words.
    ///
    /// # Complexity
    ///
    /// `O(k · span)` time and space.
    pub(crate) fn with_stitch(mut self, token_bytes: &[Vec<u8>]) -> Self {
        self.stitch = true;
        let mut clauses = Vec::new();
        for (plan_index, plan) in self.plans.iter().enumerate() {
            let mut start = 0usize;
            for (at, &token) in plan.tokens.iter().enumerate() {
                let bytes = token_bytes
                    .get(token as usize)
                    .map_or([].as_slice(), Vec::as_slice);
                let end = bytes
                    .iter()
                    .any(|byte| matches!(byte, b'.' | b'!' | b'?' | b',' | b';' | b':' | b'\n'));
                if !end {
                    continue;
                }
                let stop = at + 1;
                let len = stop - start;
                if (3..=14).contains(&len) {
                    clauses.push(StitchClause {
                        plan: plan_index,
                        tokens: plan.tokens[start..stop].to_vec(),
                    });
                }
                start = stop;
            }
        }
        self.used = vec![false; clauses.len()];
        self.clauses = clauses;
        self
    }

    /// The stitch's next token: the current clause's cursor, or the clause the exact row admits
    /// and the last output overlaps most.
    ///
    /// A candidate clause enters only when the exact row holds its first token as a successor at
    /// the gate depth, so a stitch cannot widen the row's support. `last` is the recent output;
    /// content words shared with a candidate raise its score, and a same-plan clause is preferred
    /// only while the plan's run stays below the copy limit.
    ///
    /// # Complexity
    ///
    /// `O(pool · clause)` time per boundary and `O(pool)` space.
    pub(crate) fn stitch_token(
        &mut self,
        content: &[bool],
        last: &[u32],
        supported: impl Fn(u32) -> bool,
    ) -> Option<u32> {
        if !self.stitch {
            return None;
        }
        if let Some(index) = self.current {
            let clause = &self.clauses[index];
            if self.pos < clause.tokens.len() {
                let token = clause.tokens[self.pos];
                self.pos += 1;
                self.run_words += 1;
                return Some(token);
            }
            self.current = None;
        }
        let recent: Vec<u32> = last
            .iter()
            .copied()
            .filter(|&token| content.get(token as usize).copied().unwrap_or(false))
            .collect();
        let mut best: Option<(usize, f64)> = None;
        for (index, clause) in self.clauses.iter().enumerate() {
            if self.used[index] {
                continue;
            }
            let first = *clause.tokens.first()?;
            if !supported(first) {
                continue;
            }
            let shared = clause
                .tokens
                .iter()
                .filter(|&&token| recent.contains(&token))
                .count() as f64;
            let same = clause.plan == self.last_plan;
            let fits = !same || self.run_words + clause.tokens.len() <= 15;
            let score = shared + if same && fits { 0.5 } else { 0.0 };
            if best.is_none_or(|(_, best)| score > best) {
                best = Some((index, score));
            }
        }
        let (index, _) = best?;
        self.used[index] = true;
        self.current = Some(index);
        let clause = &self.clauses[index];
        if clause.plan != self.last_plan {
            self.last_plan = clause.plan;
            self.run_words = 0;
        }
        self.pos = 1;
        self.run_words += 1;
        Some(clause.tokens[0])
    }

    /// Fill `tilt` with the per-token factor of the content expert and return whether it is
    /// active.
    ///
    /// The expert is `p0(y) · (1 + beta · bag(y)/total) / Z`, where `p0` is the exact row,
    /// `bag(y)` is the rank-weighted count of `y` in the live plans' next `window` tokens, and
    /// `Z = 1 + beta · Σ_y p0(y) · bag(y)/total`. The factor multiplies `p0`, so the support is
    /// the row's: a token the row rules out stays at zero. The factor is `1/Z` off the bag, so
    /// the expert is a proper distribution whenever `p0` is.
    ///
    /// # Complexity
    ///
    /// `O((k · window + vocab))` time and `O(vocab)` space; `k` is at most the retrieval count.
    pub(crate) fn content_tilt(&self, exact_of: impl Fn(u32) -> f64, tilt: &mut [f64]) -> bool {
        if self.beta <= 0.0 || self.mass <= 0.0 || self.window == 0 {
            return false;
        }
        let mut bag: Vec<(u32, f64)> = Vec::new();
        let mut total = 0.0f64;
        for plan in &self.plans {
            if !plan.alive {
                continue;
            }
            let stop = plan.pos.saturating_add(self.window).min(plan.tokens.len());
            for &token in &plan.tokens[plan.pos..stop] {
                match bag.iter_mut().find(|(seen, _)| *seen == token) {
                    Some((_, count)) => *count += plan.weight,
                    None => bag.push((token, plan.weight)),
                }
                total += plan.weight;
            }
        }
        if total <= 0.0 {
            return false;
        }
        let cross: f64 = bag
            .iter()
            .map(|&(token, count)| (count / total) * exact_of(token))
            .sum();
        let z = 1.0 + self.beta * cross;
        // A non-finite or non-positive normaliser has no distribution to return; NaN must fall
        // through rather than compare false and divide.
        if !z.is_finite() || z <= 0.0 {
            return false;
        }
        tilt.fill(1.0 / z);
        for (token, count) in bag {
            tilt[token as usize] = (1.0 + self.beta * count / total) / z;
        }
        true
    }

    /// The plan expert's probability at `token`: the live plans' next-token mass smoothed by the
    /// base. When no plan is alive this is exactly `base`.
    ///
    /// # Complexity
    ///
    /// `O(k)` time, `O(1)` space.
    pub(crate) fn prob(&self, token: u32, base: f64, alpha: f64) -> f64 {
        if self.slot || self.stitch || self.anchor || self.opener || self.mass <= 0.0 {
            return base;
        }
        let held: f64 = self
            .plans
            .iter()
            .filter(|plan| plan.alive && plan.tokens.get(plan.pos) == Some(&token))
            .map(|plan| plan.weight)
            .sum();
        (held + alpha * base) / (self.mass + alpha)
    }

    /// Advance each cursor past `token`. A plan that predicted it steps forward; a plan that did
    /// not is re-synced on the last four output tokens, and dropped when that suffix is absent.
    ///
    /// # Complexity
    ///
    /// `O(k * span * 4)` time, `O(1)` space.
    pub(crate) fn observe(&mut self, token: u32, output: &[u32]) {
        if self.stitch {
            // The clause cursor advances in `stitch_token`; a clause that ends is replaced at the
            // next boundary.
            return;
        }
        if self.anchor {
            // The anchor cursor advances only when a slot consumes a plan noun.
            return;
        }
        if self.opener {
            // The opener cursor advances only at an output sentence boundary.
            return;
        }
        if self.slot {
            // The content cursor advances only when a slot consumes a plan word.
            return;
        }
        if self.beta > 0.0 {
            // The content schedule advances one plan token per output token. It does not require
            // the exact next-token match the cursor uses: the row, not the plan, chooses the
            // token, so a divergent surface must not drop the content.
            for plan in &mut self.plans {
                if plan.alive {
                    plan.pos += 1;
                    if plan.pos >= plan.tokens.len() {
                        plan.alive = false;
                    }
                }
            }
            self.mass = self
                .plans
                .iter()
                .filter(|plan| plan.alive)
                .map(|plan| plan.weight)
                .sum();
            return;
        }
        let n = output.len().min(4);
        let suffix = &output[output.len() - n..];
        for plan in &mut self.plans {
            if !plan.alive {
                continue;
            }
            if plan.tokens.get(plan.pos) == Some(&token) {
                plan.pos += 1;
                plan.miss = 0;
            } else {
                let from = plan.pos.saturating_sub(2);
                let found = if n == 0 || plan.tokens.len() < from + n {
                    None
                } else {
                    plan.tokens[from..]
                        .windows(n)
                        .position(|window| window == suffix)
                        .map(|at| from + at + n)
                };
                if let Some(next) = found {
                    plan.pos = next;
                    plan.miss = 0;
                } else {
                    plan.miss += 1;
                    if plan.miss >= STORY_STALL {
                        plan.alive = false;
                    }
                    continue;
                }
            }
            if plan.pos >= plan.tokens.len() {
                plan.alive = false;
            }
        }
        self.mass = self
            .plans
            .iter()
            .filter(|plan| plan.alive)
            .map(|plan| plan.weight)
            .sum();
    }
}

/// The scoring pass's view of the plan expert: the fit corpus the stories come from, the story
/// offset of each val document, and the plan parameters.
pub(crate) struct StoryView<'a> {
    pub(crate) index: &'a RetrievalIndex,
    pub(crate) fit_stream: &'a [u32],
    pub(crate) fit_ranges: &'a [(usize, usize)],
    pub(crate) val_story: &'a [u32],
    pub(crate) content: &'a [bool],
    pub(crate) k: usize,
    pub(crate) span: usize,
    pub(crate) alpha: f64,
    /// Positive switches the expert to the content tilt; see [`StoryRead::content_tilt`].
    pub(crate) content_beta: f64,
    /// The content window ahead of the schedule position.
    pub(crate) content_window: usize,
}

impl StoryView<'_> {
    /// The plans for one val document: its prompt prefix selects the training stories.
    ///
    /// # Complexity
    ///
    /// `O(k * span + index.top_k)`, the index lookup's cost plus the plan copy.
    pub(crate) fn read(&self, doc: &[u32], story_offset: usize) -> Option<StoryRead> {
        if story_offset == 0 || story_offset >= doc.len() {
            return None;
        }
        let docs = self.index.top_k(&doc[..story_offset], self.content, self.k);
        StoryRead::fit(
            self.index,
            self.fit_ranges,
            self.fit_stream,
            &docs,
            self.span,
        )
        .map(|read| read.with_content(self.content_beta, self.content_window))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(plans: Vec<(Vec<u32>, f64)>) -> StoryRead {
        let mass = plans.iter().map(|(_, weight)| weight).sum();
        StoryRead {
            plans: plans
                .into_iter()
                .map(|(tokens, weight)| StoryPlan {
                    tokens,
                    pos: 0,
                    weight,
                    alive: true,
                    miss: 0,
                    content_pos: 0,
                })
                .collect(),
            mass,
            beta: 0.0,
            window: 0,
            slot: false,
            stitch: false,
            clauses: Vec::new(),
            used: Vec::new(),
            current: None,
            pos: 0,
            last_plan: 0,
            run_words: 0,
            anchors: Vec::new(),
            anchor_pos: 0,
            active: Vec::new(),
            active_at: 0,
            anchor: false,
            openers: Vec::new(),
            opener_pos: 0,
            opener: false,
        }
    }

    #[test]
    fn the_plan_predicts_its_next_token() {
        let mut plan = read(vec![(vec![7, 8, 9], 1.0)]);
        let first = plan.prob(7, 0.0, 0.5);
        assert!((first - 1.0 / 1.5).abs() < 1e-12);
        assert_eq!(plan.prob(8, 0.0, 0.5), 0.0);
        plan.observe(7, &[7]);
        assert!((plan.prob(8, 0.0, 0.5) - 1.0 / 1.5).abs() < 1e-12);
    }

    #[test]
    fn a_divergent_plan_resyncs_on_the_output_suffix() {
        let mut plan = read(vec![(vec![1, 2, 3, 4, 5], 1.0)]);
        // The base emitted `2, 3`, which the plan has later than its cursor; the cursor jumps
        // past the matched span.
        plan.observe(3, &[2, 3]);
        assert!(plan.plans[0].alive);
        assert_eq!(plan.plans[0].pos, 3);
        assert!((plan.prob(4, 0.0, 0.5) - 1.0 / 1.5).abs() < 1e-12);
    }

    #[test]
    fn a_plan_with_no_suffix_match_stalls_then_drops() {
        let mut plan = read(vec![(vec![1, 2, 3], 1.0)]);
        plan.observe(9, &[9]);
        assert!(plan.plans[0].alive);
        for _ in 0..STORY_STALL {
            plan.observe(9, &[9]);
        }
        assert!(!plan.plans[0].alive);
        assert_eq!(plan.prob(1, 0.25, 0.5), 0.25);
    }

    #[test]
    fn the_rank_weights_split_the_mass() {
        let plan = read(vec![(vec![1], 1.0), (vec![1], 0.5)]);
        let p = plan.prob(1, 0.0, 0.0);
        assert!((p - 1.0).abs() < 1e-12);
        let other = plan.prob(2, 0.0, 0.0);
        assert_eq!(other, 0.0);
    }

    #[test]
    fn the_content_tilt_keeps_the_row_support() {
        let plan = read(vec![(vec![7, 8], 1.0)]).with_content(1.0, 2);
        let mut tilt = vec![0.0f64; 10];
        // The row places half its mass on 7 and a quarter each on 1 and 2.
        let exact = |token: u32| match token {
            7 => 0.5,
            1 => 0.25,
            2 => 0.25,
            _ => 0.0,
        };
        assert!(plan.content_tilt(exact, &mut tilt));
        // The bag is {7: 1/2, 8: 1/2}; Z = 1 + beta * p0(7)/2 = 1.25.
        assert!((tilt[7] - 1.2).abs() < 1e-12);
        assert!((tilt[1] - 0.8).abs() < 1e-12);
        assert_eq!(tilt[3], 0.8);
        let mass: f64 = [7u32, 1, 2]
            .iter()
            .map(|&token| exact(token) * tilt[token as usize])
            .sum();
        assert!((mass - 1.0).abs() < 1e-12);
    }

    #[test]
    fn the_anchor_read_takes_only_noun_phrase_heads() {
        // "The laughter won't stop. The rain does not matter."
        let mut token_bytes = vec![Vec::new(); 9];
        token_bytes[1] = b" The".to_vec();
        token_bytes[2] = b" laughter".to_vec();
        token_bytes[3] = b" won".to_vec();
        token_bytes[4] = b"'t".to_vec();
        token_bytes[5] = b" stop".to_vec();
        token_bytes[6] = b".".to_vec();
        token_bytes[7] = b" rain".to_vec();
        token_bytes[8] = b" does".to_vec();
        let mut plan = read(vec![(vec![1, 2, 3, 4, 5, 6, 7, 8], 1.0)]).with_anchor(&token_bytes);
        // Only `laughter` follows a determiner; `stop` and `rain` do not.
        assert_eq!(plan.anchors, vec![(0, vec![2])]);
        assert_eq!(plan.anchor_word(true, |_| true), Some(2));
        assert_eq!(plan.anchor_word(true, |_| true), None);
        // An unsupported anchor is skipped, not emitted.
        let mut plan = read(vec![(vec![1, 2, 3], 1.0)]).with_anchor(&token_bytes);
        assert_eq!(plan.anchor_word(true, |_| false), None);
    }

    #[test]
    fn the_opener_forces_only_a_sentence_opening_the_row_admits() {
        // "The laughter won't stop. The rain does not matter."
        let mut token_bytes = vec![Vec::new(); 10];
        token_bytes[1] = b" The".to_vec();
        token_bytes[2] = b" laughter".to_vec();
        token_bytes[3] = b" won".to_vec();
        token_bytes[4] = b"'t".to_vec();
        token_bytes[5] = b" stop".to_vec();
        token_bytes[6] = b".".to_vec();
        token_bytes[7] = b" The".to_vec();
        token_bytes[8] = b" rain".to_vec();
        token_bytes[9] = b" does".to_vec();
        let mut plan =
            read(vec![(vec![1, 2, 3, 4, 5, 6, 7, 8, 9], 1.0)]).with_opener(&token_bytes, 3);
        // The first sentence opens with three tokens and stops at the full stop.
        assert_eq!(plan.openers, vec![(0, vec![1, 2, 3]), (0, vec![7, 8, 9])]);
        assert_eq!(plan.opener_word(false, |_| true), None);
        assert_eq!(plan.opener_word(true, |_| true), Some(1));
        assert_eq!(plan.opener_word(false, |_| true), Some(2));
        assert_eq!(plan.opener_word(false, |_| true), Some(3));
        assert_eq!(plan.opener_word(false, |_| true), None);
        // The next boundary takes the next sentence.
        assert_eq!(plan.opener_word(true, |token| token == 7), Some(7));
        assert_eq!(plan.opener_word(false, |_| true), Some(8));
        // An unsupported first token is skipped, not forced.
        let mut plan =
            read(vec![(vec![1, 2, 3, 4, 5, 6, 7, 8, 9], 1.0)]).with_opener(&token_bytes, 3);
        assert_eq!(plan.opener_word(true, |_| false), None);
    }

    #[test]
    fn the_stitch_emits_a_clause_only_when_the_row_admits_its_first_token() {
        let mut token_bytes = vec![Vec::new(); 8];
        token_bytes[3] = b".".to_vec();
        token_bytes[6] = b".".to_vec();
        let mut plan = read(vec![(vec![1, 2, 3, 4, 5, 6], 1.0)]).with_stitch(&token_bytes);
        let content = [true; 8];
        // Only the first clause's first token is in the row.
        assert_eq!(
            plan.stitch_token(&content, &[], |token| token == 1),
            Some(1)
        );
        assert_eq!(plan.stitch_token(&content, &[], |_| true), Some(2));
        assert_eq!(plan.stitch_token(&content, &[], |_| true), Some(3));
        // The second clause is not admitted, so the stitch stops rather than widening the row.
        assert_eq!(plan.stitch_token(&content, &[], |_| false), None);
    }

    #[test]
    fn the_slot_read_takes_the_next_supported_content_word() {
        let mut plan = read(vec![(vec![7, 8, 9], 1.0)]).with_slot();
        let content = [
            false, false, false, false, false, false, false, true, true, true,
        ];
        let supported = |token: u32| token >= 8;
        assert_eq!(plan.slot_word(supported, &content), Some(8));
        assert_eq!(plan.slot_word(supported, &content), Some(9));
        assert_eq!(plan.slot_word(supported, &content), None);
        // A content word the row does not hold is skipped, not emitted.
        let mut plan = read(vec![(vec![8, 9], 1.0)]).with_slot();
        assert_eq!(plan.slot_word(|_| false, &content), None);
    }

    #[test]
    fn the_content_schedule_advances_without_a_match() {
        let mut plan = read(vec![(vec![1, 2, 3], 1.0)]).with_content(1.0, 2);
        plan.observe(9, &[9]);
        assert_eq!(plan.plans[0].pos, 1);
        assert!(plan.plans[0].alive);
        plan.observe(9, &[9, 9]);
        plan.observe(9, &[9, 9, 9]);
        assert!(!plan.plans[0].alive);
        assert_eq!(plan.mass, 0.0);
    }
}
