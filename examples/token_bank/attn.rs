//! Count attention: the exact continuation row over a document-local key bank.

use crate::*;

/// The components of the `convex` read: the KN base, the document counts, the decay caches and the
/// in-document n-gram contexts.
pub(crate) const MAX_EXPERTS: usize = 24;
/// Half-bit surprise bins from 0 to 24 bits/token; the last bin holds the tail.
pub(crate) const SURPRISE_BINS: usize = 49;

/// The count attention head: a document-local, content-keyed shifted copy.
///
/// At position `t` a cell `(key length, query offset rho, read offset delta)` takes the key ending
/// at `t - rho` and counts its earlier occurrences in the document. The cell that carries the
/// largest continuation count selects the key; the read is that key's exact continuation row:
///
/// ```text
/// p(y | key, delta) = c(key, delta, y) / c(key, delta, ·)
///                  = softmax_y(log c(key, delta, y))
/// ```
///
/// Softmax attention over log-count logits is count attention at temperature 1: the score is the
/// count, the normalization is the row total, and no fitted statistic enters the read. The row is
/// smoothed by the base row with one pseudo-count so an unseen continuation keeps base mass.
pub(crate) const ATTN_KEY_LEN_MAX: usize = 2;
pub(crate) const ATTN_RHO: usize = 12;
pub(crate) const ATTN_DELTA: usize = 6;
pub(crate) const ATTN_CELLS: usize = ATTN_KEY_LEN_MAX * ATTN_RHO * ATTN_DELTA;
/// The most recent earlier occurrences a cell's row counts. A key repeated more often keeps its
/// most recent continuations; the cut is exact over that support, the same read dial as the long
/// head's candidate cap.
pub(crate) const ATTN_MAX_CANDIDATES: usize = 32;
/// The additive base mass of the read, one pseudo-count. The row is `c / (total + 1)` and the
/// base supplies `base / (total + 1)`, so an unseen continuation keeps mass instead of zero.
pub(crate) const ATTN_ALPHA: f64 = 1.0;
/// A chat answer cue with less than this much mass on its best first token abstains: the mixture
/// has no answer, and continuing would replay the question.
pub(crate) const ABSTAIN_BITS: f64 = 2.0;
/// A copy key must be at most this common in the corpus; a common key is not a pointer.
pub(crate) const ATTN_COPY_MAX_COUNT: u32 = 30_000;

/// The corpus counts the head reads for the gate's key-count feature and the span copy.
pub(crate) struct CountAttn {
    pub(crate) unigram: Vec<u32>,
    pub(crate) bigram: HashMap<u64, u32>,
}

/// The per-document key index: every key occurrence in order, so a query can bisect for the
/// occurrences of its key.
#[derive(Default)]
pub(crate) struct AttnDoc {
    pub(crate) unigram: HashMap<u32, Vec<u32>>,
    pub(crate) bigram: HashMap<u64, Vec<u32>>,
}

impl AttnDoc {
    pub(crate) fn reset(&mut self) {
        self.unigram.clear();
        self.bigram.clear();
    }

    /// Index both keys ending at `pos`.
    pub(crate) fn push(&mut self, doc: &[u32], pos: usize) {
        self.unigram.entry(doc[pos]).or_default().push(pos as u32);
        if pos > 0 {
            self.bigram
                .entry(pack_pair(doc[pos - 1], doc[pos]))
                .or_default()
                .push((pos - 1) as u32);
        }
    }
}

pub(crate) fn pack_pair(first: u32, second: u32) -> u64 {
    (u64::from(first) << 32) | u64::from(second)
}

/// The count-attention read: the selected key's exact continuation row.
///
/// `candidates` is `(token, count)` in descending count, most recent first on ties; `total` is the
/// row's count sum, the denominator of the cut. `agreement` is `candidate[0].1 / total`, the row's
/// top-1 share; `key_count` and `cell` are the selected cell's, carried for the gate.
#[derive(Clone, Debug, Default)]
pub(crate) struct AttnRead {
    pub(crate) candidates: Vec<(u32, u32)>,
    pub(crate) total: u32,
    pub(crate) agreement: f64,
    pub(crate) key_count: u32,
    pub(crate) cell: usize,
}

pub(crate) fn attn_cell(key_len: usize, rho: usize, delta: usize) -> usize {
    ((key_len - 1) * ATTN_RHO + (rho - 1)) * ATTN_DELTA + (delta - 1)
}

impl CountAttn {
    /// Count the corpus unigrams and bigrams.
    ///
    /// The read itself is document-local and needs none of these counts; they are the gate's
    /// `key_count` observable and the span copy's rarity filter.
    pub(crate) fn fit(docs: &[&[u32]], vocab: u32) -> Self {
        let mut unigram = vec![0u32; vocab as usize];
        let mut bigram: HashMap<u64, u32> = HashMap::new();
        for &doc in docs {
            for &token in doc {
                unigram[token as usize] += 1;
            }
            for pair in doc.windows(2) {
                *bigram.entry(pack_pair(pair[0], pair[1])).or_insert(0) += 1;
            }
        }
        Self { unigram, bigram }
    }

    /// The exact cut of the strongest cell: the continuation counts at the selected read offset
    /// over the key's earlier occurrences, in descending count.
    ///
    /// Each cell `(key length, rho, delta)` counts the continuation at offset `delta` over the
    /// most recent [`ATTN_MAX_CANDIDATES`] occurrences of its key before the query key. The cell
    /// with the largest single continuation count selects the key; ties go to the larger row,
    /// then to the earlier cell. The read is the selected cell's row, the exact conditional at
    /// temperature 1.
    ///
    /// # Complexity
    ///
    /// `O(ATTN_CELLS · ATTN_MAX_CANDIDATES)` worst-case time for the key scan plus
    /// `O(ATTN_MAX_CANDIDATES)` to rebuild the selected row; space is `O(distinct continuations)`
    /// per key.
    pub(crate) fn read(&self, index: &AttnDoc, doc: &[u32], t: usize) -> Option<AttnRead> {
        // Keyed by `(delta, token)` for one key at a time; clearing per key keeps one allocation.
        let mut scratch: HashMap<u64, u32> = HashMap::new();
        // `(max continuation count, row total, cell, corpus key count)`.
        let mut best: Option<(u32, u32, usize, u32)> = None;
        for key_len in 1..=ATTN_KEY_LEN_MAX {
            for rho in 1..=ATTN_RHO {
                let Some(end) = t.checked_sub(rho) else {
                    continue;
                };
                if end + 1 < key_len {
                    continue;
                }
                let start = end + 1 - key_len;
                let (positions, key_count) = if key_len == 1 {
                    (
                        index.unigram.get(&doc[end]),
                        self.unigram.get(doc[end] as usize).copied().unwrap_or(0),
                    )
                } else {
                    let key = pack_pair(doc[start], doc[end]);
                    (
                        index.bigram.get(&key),
                        self.bigram.get(&key).copied().unwrap_or(0),
                    )
                };
                let Some(positions) = positions else {
                    continue;
                };
                let cut = positions.partition_point(|&position| (position as usize) < start);
                if cut == 0 {
                    continue;
                }
                scratch.clear();
                let mut totals = [0u32; ATTN_DELTA];
                let mut maxes = [0u32; ATTN_DELTA];
                let mut taken = 0usize;
                for &position in positions[..cut].iter().rev() {
                    let base = position as usize + key_len - 1;
                    let mut counted = false;
                    for delta in 1..=ATTN_DELTA {
                        let read = base + delta;
                        if read >= t {
                            continue;
                        }
                        let slot = ((delta as u64) << 32) | u64::from(doc[read]);
                        let count = scratch.entry(slot).or_insert(0);
                        *count += 1;
                        totals[delta - 1] += 1;
                        maxes[delta - 1] = maxes[delta - 1].max(*count);
                        counted = true;
                    }
                    if counted {
                        taken += 1;
                        if taken >= ATTN_MAX_CANDIDATES {
                            break;
                        }
                    }
                }
                for delta in 1..=ATTN_DELTA {
                    if maxes[delta - 1] == 0 {
                        continue;
                    }
                    let candidate = (maxes[delta - 1], totals[delta - 1]);
                    let better = match best {
                        None => true,
                        Some((best_max, best_total, _, _)) => candidate > (best_max, best_total),
                    };
                    if better {
                        best = Some((
                            candidate.0,
                            candidate.1,
                            attn_cell(key_len, rho, delta),
                            key_count,
                        ));
                    }
                }
            }
        }
        let (_, _, cell, key_count) = best?;
        let key_len = cell / (ATTN_RHO * ATTN_DELTA) + 1;
        let rem = cell % (ATTN_RHO * ATTN_DELTA);
        let rho = rem / ATTN_DELTA + 1;
        let delta = rem % ATTN_DELTA + 1;
        let end = t.checked_sub(rho)?;
        let start = end + 1 - key_len;
        let positions = if key_len == 1 {
            index.unigram.get(&doc[end])?
        } else {
            index.bigram.get(&pack_pair(doc[start], doc[end]))?
        };
        let cut = positions.partition_point(|&position| (position as usize) < start);
        let mut candidates: Vec<(u32, u32)> = Vec::new();
        let mut total = 0u32;
        let mut taken = 0usize;
        for &position in positions[..cut].iter().rev() {
            let read = position as usize + key_len - 1 + delta;
            if read >= t {
                continue;
            }
            let token = doc[read];
            match candidates.iter_mut().find(|(seen, _)| *seen == token) {
                Some((_, count)) => *count += 1,
                None => candidates.push((token, 1)),
            }
            total += 1;
            taken += 1;
            if taken >= ATTN_MAX_CANDIDATES {
                break;
            }
        }
        // Descending count; the sort is stable, so ties keep the most recent continuation first.
        candidates.sort_by(|a, b| b.1.cmp(&a.1));
        let best_count = candidates.first()?.1;
        Some(AttnRead {
            candidates,
            total,
            agreement: f64::from(best_count) / f64::from(total),
            key_count,
            cell,
        })
    }

    /// The earlier occurrence a copy should start after: the rarest distant key with at most
    /// `max_count` corpus occurrences. Returns the source position and the key length.
    pub(crate) fn span_source(
        &self,
        index: &AttnDoc,
        doc: &[u32],
        t: usize,
        max_count: u32,
    ) -> Option<(usize, usize)> {
        let mut best: Option<(u64, usize, usize)> = None;
        for key_len in 1..=ATTN_KEY_LEN_MAX {
            for rho in 4..=ATTN_RHO {
                let Some(end) = t.checked_sub(rho) else {
                    break;
                };
                if end + 1 < key_len {
                    continue;
                }
                let start = end + 1 - key_len;
                let (positions, key_count) = if key_len == 1 {
                    (
                        index.unigram.get(&doc[end]),
                        self.unigram.get(doc[end] as usize).copied().unwrap_or(0),
                    )
                } else {
                    let key = pack_pair(doc[start], doc[end]);
                    (
                        index.bigram.get(&key),
                        self.bigram.get(&key).copied().unwrap_or(0),
                    )
                };
                if key_count == 0 || key_count > max_count {
                    continue;
                }
                let Some(positions) = positions else {
                    continue;
                };
                let cut = positions.partition_point(|&position| (position as usize) < start);
                if cut == 0 {
                    continue;
                }
                let occurrence = positions[cut - 1] as usize;
                // Rarity per named token: a two-token key is not defeated by a common one-token
                // prefix of itself.
                let score = u64::from(key_count) * 2 / key_len as u64;
                let better = match best {
                    None => true,
                    Some((best_score, _, _)) => score < best_score,
                };
                if better {
                    best = Some((score, occurrence, key_len));
                }
            }
        }
        best.map(|(_, occurrence, key_len)| (occurrence + key_len, key_len))
    }

    /// The exact row at `y`, smoothed by the base row with one pseudo-count.
    ///
    /// `(c(y) + base(y)) / (total + 1)` is a proper distribution whenever `base` is: the observed
    /// counts supply `total/(total + 1)` and the base supplies the remaining `1/(total + 1)`.
    /// Unlike a one-hot with a uniform floor, a token the row did not name keeps the base model's
    /// own density, and a token the row named often keeps its count share.
    ///
    /// # Complexity
    ///
    /// `O(distinct continuations)` time for the linear lookup and `O(1)` space.
    pub(crate) fn prob(read: Option<&AttnRead>, y: u32, base: f64) -> f64 {
        let Some(read) = read else {
            return base;
        };
        let count = read
            .candidates
            .iter()
            .find_map(|&(token, count)| (token == y).then_some(count))
            .unwrap_or(0);
        (f64::from(count) + ATTN_ALPHA * base) / (f64::from(read.total) + ATTN_ALPHA)
    }
}
