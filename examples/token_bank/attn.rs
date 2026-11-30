//! Count attention: precision cells over key length, offset and rarity.

use crate::*;

/// The components of the `convex` read: the KN base, the document counts, the decay caches and the
/// in-document n-gram contexts.
pub(crate) const MAX_EXPERTS: usize = 24;
/// Half-bit surprise bins from 0 to 24 bits/token; the last bin holds the tail.
pub(crate) const SURPRISE_BINS: usize = 49;

/// The count attention head: a document-local, content-keyed shifted copy.
///
/// At position `t` a cell `(key length, query offset rho, read offset delta)` takes the key ending
/// at `t - rho`, finds its most recent earlier occurrence `i` in the document, and predicts the
/// token at `i + key length - 1 + delta`. A cell is scored by its precision on the fit corpus,
/// conditioned on the key's corpus rarity; the head attends to the single highest-scoring firing
/// cell. Precision and rarity are counts, so the fit has no gradient step.
pub(crate) const ATTN_KEY_LEN_MAX: usize = 2;
pub(crate) const ATTN_RHO: usize = 12;
pub(crate) const ATTN_DELTA: usize = 6;
pub(crate) const ATTN_CELLS: usize = ATTN_KEY_LEN_MAX * ATTN_RHO * ATTN_DELTA;
/// Rarity buckets over the key's corpus count: a repeated common n-gram is noise, a repeated rare
/// key is a pointer.
pub(crate) const ATTN_BUCKETS: [(u32, u32); 8] = [
    (0, 10),
    (10, 100),
    (100, 1_000),
    (1_000, 3_000),
    (3_000, 10_000),
    (10_000, 30_000),
    (30_000, 100_000),
    (100_000, u32::MAX),
];
/// The uniform floor mixed into the head's read, so a wrong candidate cannot veto the mixture.
pub(crate) const ATTN_EPS: f64 = 0.15;
/// A chat answer cue with less than this much mass on its best first token abstains: the mixture
/// has no answer, and continuing would replay the question.
pub(crate) const ABSTAIN_BITS: f64 = 2.0;
/// A copy key must be at most this common in the corpus; a common key is not a pointer.
pub(crate) const ATTN_COPY_MAX_COUNT: u32 = 30_000;
/// The precision fit samples every this many positions of the fit corpus.
pub(crate) const ATTN_FIT_STRIDE: usize = 8;

/// Fitted count attention: the precision table and the corpus counts that set a key's rarity.
pub(crate) struct CountAttn {
    /// `ATTN_CELLS * ATTN_BUCKETS.len()`, precision per cell and rarity bucket.
    pub(crate) precision: Vec<f64>,
    pub(crate) unigram: Vec<u32>,
    pub(crate) bigram: HashMap<u64, u32>,
    pub(crate) total: u64,
}

/// The per-document key index: every key occurrence in order, so a query can bisect for the most
/// recent occurrence before the query key.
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

pub(crate) fn attn_cell(key_len: usize, rho: usize, delta: usize) -> usize {
    ((key_len - 1) * ATTN_RHO + (rho - 1)) * ATTN_DELTA + (delta - 1)
}

pub(crate) fn attn_bucket(count: u32) -> usize {
    ATTN_BUCKETS
        .iter()
        .position(|&(low, high)| count >= low && count < high)
        .unwrap_or(ATTN_BUCKETS.len() - 1)
}

impl CountAttn {
    /// Count the corpus, then fit each cell's precision over sampled fit positions.
    pub(crate) fn fit(docs: &[&[u32]], vocab: u32, threads: usize) -> Self {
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
        let total: u64 = unigram.iter().map(|&count| u64::from(count)).sum();
        let slots = ATTN_CELLS * ATTN_BUCKETS.len();
        let mut attn = Self {
            precision: vec![0.0; slots],
            unigram,
            bigram,
            total,
        };
        let workers = threads.max(1).min(docs.len().max(1));
        let parts: Vec<(Vec<u64>, Vec<u64>)> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .map(|worker| {
                    let attn = &attn;
                    scope.spawn(move || {
                        let mut fires = vec![0u64; slots];
                        let mut hits = vec![0u64; slots];
                        let mut index = AttnDoc::default();
                        let mut buf = Vec::new();
                        let mut doc_index = worker;
                        while doc_index < docs.len() {
                            let doc = docs[doc_index];
                            index.reset();
                            let mut pushed = 0usize;
                            for t in (1..doc.len()).step_by(ATTN_FIT_STRIDE) {
                                while pushed < t {
                                    index.push(doc, pushed);
                                    pushed += 1;
                                }
                                attn.fires(&index, doc, t, &mut buf);
                                let y = doc[t];
                                for &(cell, candidate, key_count) in &buf {
                                    let slot = cell * ATTN_BUCKETS.len() + attn_bucket(key_count);
                                    fires[slot] += 1;
                                    hits[slot] += u64::from(candidate == y);
                                }
                            }
                            doc_index += workers;
                        }
                        (hits, fires)
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().expect("count attention worker"))
                .collect()
        });
        let mut hits = vec![0u64; slots];
        let mut fires = vec![0u64; slots];
        for (part_hits, part_fires) in parts {
            for slot in 0..slots {
                hits[slot] += part_hits[slot];
                fires[slot] += part_fires[slot];
            }
        }
        for slot in 0..slots {
            // Add-one prior: a cell that fired three times cannot outrank one that fired
            // thousands, and no cell is exactly certain.
            attn.precision[slot] = (hits[slot] as f64 + 0.5) / (fires[slot] as f64 + 1.0);
        }
        attn
    }

    /// All firing `(cell, candidate, key corpus count)` triples at position `t`.
    pub(crate) fn fires(
        &self,
        index: &AttnDoc,
        doc: &[u32],
        t: usize,
        out: &mut Vec<(usize, u32, u32)>,
    ) {
        out.clear();
        for key_len in 1..=ATTN_KEY_LEN_MAX {
            for rho in 1..=ATTN_RHO {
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
                let Some(positions) = positions else {
                    continue;
                };
                let cut = positions.partition_point(|&position| (position as usize) < start);
                if cut == 0 {
                    continue;
                }
                let occurrence = positions[cut - 1] as usize;
                for delta in 1..=ATTN_DELTA {
                    let read = occurrence + key_len - 1 + delta;
                    if read < t {
                        out.push((attn_cell(key_len, rho, delta), doc[read], key_count));
                    }
                }
            }
        }
    }

    /// The selected candidate, its precision, the key's corpus count and the winning cell.
    pub(crate) fn read(
        &self,
        index: &AttnDoc,
        doc: &[u32],
        t: usize,
        buf: &mut Vec<(usize, u32, u32)>,
    ) -> Option<(u32, f64, u32, usize)> {
        self.fires(index, doc, t, buf);
        let mut best: Option<(f64, u32, f64, u32, usize)> = None;
        for &(cell, candidate, key_count) in buf.iter() {
            let slot = cell * ATTN_BUCKETS.len() + attn_bucket(key_count);
            let precision = self.precision[slot];
            let rarity = -(f64::from(key_count.max(1)) / self.total as f64).log2();
            let score = rarity + precision.max(1e-6).log2();
            let better = match best {
                None => true,
                Some((best_score, _, _, _, _)) => score > best_score,
            };
            if better {
                best = Some((score, candidate, precision, key_count, cell));
            }
        }
        best.map(|(_, candidate, precision, key_count, cell)| {
            (candidate, precision, key_count, cell)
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

    /// The head's read at `y` as a calibrated correction on the base distribution.
    ///
    /// The residual `1 - precision` goes to `p0`, not to the uniform floor. Spread over 16k tokens
    /// a 70%-precise candidate costs ~16 bits when wrong, so the convex mixture cannot give the
    /// head a weight that pays for itself; against `p0` the wrong case costs the base model's own
    /// bits, and the weight buys the precision the cell actually measured.
    pub(crate) fn prob(read: Option<(u32, f64, u32, usize)>, y: u32, vocab: u32, base: f64) -> f64 {
        let Some((candidate, precision, _, _)) = read else {
            return base;
        };
        let candidate_mass = if y == candidate { precision } else { 0.0 };
        let residual = (1.0 - precision).mul_add(base, candidate_mass);
        (1.0 - ATTN_EPS).mul_add(residual, ATTN_EPS / f64::from(vocab))
    }
}
