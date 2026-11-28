//! The per-document recency cache: one document's own token counts and its recent window.
//!
//! An n-gram model averages over the corpus, so a token the current document has already repeated
//! several times still carries the corpus prior. A document cache is the local/global split read at
//! the document scale: the counts are the document's own, and the window supplies the candidate set
//! that a conditional model cannot enumerate from a hash table keyed by context.
//!
//! The read is the same smoothed form as a count head, with the document's own mass as the total:
//!
//! ```text
//! p_doc(c) = (count_doc(c) + alpha·p0(c)) / (n_doc + alpha)
//! ```
//!
//! `p0` is the model the cache backs off to. At `n_doc = 0` the read is `p0`, so a cache is a
//! no-op at the start of a document and grows into the document's distribution as it fills.
//!
//! # Domain
//!
//! Counts saturate at `u16::MAX` and the total at `u32::MAX`; a document longer than 4.29 billion
//! tokens or one token repeated more than 65,535 times keeps a correct total but a clipped count.
//! Neither is reachable from a `ClimbMix` document.
//!
//! # Complexity
//!
//! `push`, `count` and `reset` are `O(1)` expected time. `recent` is `O(1)`. Space is
//! `O(distinct tokens in the document + window)`.

use std::collections::HashMap;
use std::collections::VecDeque;

/// One document's token counts and the tail of its stream.
#[derive(Clone, Debug)]
pub struct DocCache {
    counts: HashMap<u32, u16>,
    total: u32,
    recent: VecDeque<u32>,
    width: usize,
}

impl DocCache {
    /// An empty cache whose recent window holds the last `width` tokens.
    ///
    /// # Complexity
    ///
    /// `O(width)` space, `O(1)` time.
    #[must_use]
    pub fn new(width: usize) -> Self {
        Self {
            counts: HashMap::new(),
            total: 0,
            recent: VecDeque::with_capacity(width.max(1)),
            width,
        }
    }

    /// Drop every count: the next token starts a new document.
    ///
    /// # Complexity
    ///
    /// `O(distinct tokens)` time, `O(1)` amortised.
    pub fn reset(&mut self) {
        self.counts.clear();
        self.total = 0;
        self.recent.clear();
    }

    /// Fold one observed token into the document.
    ///
    /// # Complexity
    ///
    /// `O(1)` expected time.
    pub fn push(&mut self, token: u32) {
        let count = self.counts.entry(token).or_insert(0);
        *count = count.saturating_add(1);
        self.total = self.total.saturating_add(1);
        if self.width > 0 {
            if self.recent.len() == self.width {
                self.recent.pop_front();
            }
            self.recent.push_back(token);
        }
    }

    /// How many times the document has shown `token`.
    #[must_use]
    pub fn count(&self, token: u32) -> u16 {
        self.counts.get(&token).copied().unwrap_or(0)
    }

    /// The number of tokens the document has shown.
    #[must_use]
    pub const fn total(&self) -> u32 {
        self.total
    }

    /// The last `width` tokens, oldest first.
    pub fn recent(&self) -> impl Iterator<Item = u32> + '_ {
        self.recent.iter().copied()
    }

    /// The number of distinct tokens the document has shown.
    #[must_use]
    pub fn distinct(&self) -> usize {
        self.counts.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_window_is_bounded_and_ordered() {
        let mut cache = DocCache::new(3);
        for token in [1, 2, 3, 4] {
            cache.push(token);
        }
        assert_eq!(cache.recent().collect::<Vec<_>>(), vec![2, 3, 4]);
        assert_eq!(cache.total(), 4, "the window is not the total");
    }

    #[test]
    fn the_count_sees_every_occurrence_not_only_the_window() {
        let mut cache = DocCache::new(2);
        for _ in 0..5 {
            cache.push(7);
        }
        cache.push(8);
        assert_eq!(cache.count(7), 5);
        assert_eq!(cache.recent().collect::<Vec<_>>(), vec![7, 8]);
        assert_eq!(cache.distinct(), 2);
    }

    #[test]
    fn a_reset_drops_the_document() {
        let mut cache = DocCache::new(4);
        cache.push(1);
        cache.push(2);
        cache.reset();
        assert_eq!(cache.count(1), 0);
        assert_eq!(cache.total(), 0);
        assert_eq!(cache.recent().count(), 0);
        assert_eq!(cache.distinct(), 0);
    }

    #[test]
    fn a_zero_width_window_still_counts() {
        let mut cache = DocCache::new(0);
        cache.push(1);
        cache.push(1);
        assert_eq!(cache.count(1), 2);
        assert_eq!(cache.total(), 2);
        assert_eq!(cache.recent().count(), 0);
    }
}
