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
}

/// The prompt-selected plans, in retrieval-rank order.
pub(crate) struct StoryRead {
    pub(crate) plans: Vec<StoryPlan>,
    pub(crate) mass: f64,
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
            });
        }
        (!plans.is_empty()).then_some(Self { plans, mass })
    }

    /// The plan expert's probability at `token`: the live plans' next-token mass smoothed by the
    /// base. When no plan is alive this is exactly `base`.
    ///
    /// # Complexity
    ///
    /// `O(k)` time, `O(1)` space.
    pub(crate) fn prob(&self, token: u32, base: f64, alpha: f64) -> f64 {
        if self.mass <= 0.0 {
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
                })
                .collect(),
            mass,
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
}
