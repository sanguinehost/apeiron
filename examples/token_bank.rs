//! The token bank at small scale: candidate recall, effective head rank, and the count gate in
//! bits per byte.
//!
//! ```sh
//! cargo run --release --example token_bank -- pretok \
//!   --file ~/data/climbmix/train.bin --tokenizer ~/data/tok/qwen3.json \
//!   --bytes 200000000 --cap 32768 --out /tmp/fit.tok
//! cargo run --release --example token_bank -- run \
//!   --fit /tmp/fit.tok --val /tmp/val.tok --tokenizer ~/data/tok/qwen3.json \
//!   --heads 24 --bits 21
//! ```
//!
//! `pretok` writes little-endian `u32` ids with `u32::MAX` after every NUL-delimited document.
//! `run` fits the bank on `--fit`, splits `--val` in half by document, fits the gate on the first
//! half, and reports on the second.
//!
//! The base is the add-one unigram `p0`. Each head turns its retained counts into a conditional
//! over the candidate set `C` it returns:
//!
//! ```text
//! p_h(c) = (cnt_h(c) + alpha * p0(c)) / (S_h + alpha),   S_h = sum_{c in C} cnt_h(c)
//! g_h(c) = ln(p_h(c) / p0(c))
//! ```
//!
//! A non-candidate keeps the base. The read is the log-linear count gate
//!
//! ```text
//! p(c) ∝ p0(c) * exp(sum_h lambda_h * g_h(c))   (c in C)
//! p(c) ∝ p0(c)                                  (c not in C)
//! ```
//!
//! with every `lambda_h` fit by a diagonal Newton step on the tune half, starting from
//! `lambda = 0` (the unigram). The normalization is
//! `z = 1 + sum_{c in C} p0(c) (exp(lift(c)) - 1)`, so the read is normalized over the full
//! alphabet and a successor the bank did not retain keeps the base probability instead of an
//! overconfident head tail. The head's unretained mass is left to `p0`.
//!
//! This is a probe, not a claim: the tokenizer is 32,768 Qwen3 merges plus the 256 byte tokens
//! (33,024 ids), the count fit splits the heads across `--threads` workers, and the 26 GB pass is
//! a separate run.

#![allow(
    clippy::cast_precision_loss,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::needless_range_loop,
    clippy::similar_names,
    clippy::too_many_lines,
    reason = "the probe reports f64 bits over counts below 2^53, indexes parallel candidate \
              arrays, and is one linear pass; the casts are exact and the loops name the index"
)]

use apeiron::doc_cache::DocCache;
use apeiron::format::bpe::Bpe;
use apeiron::match_head::{Match, MatchHead};
use apeiron::token_bank::{
    doc_hash, Context, HeadSpec, Hit, KeyMode, TokenBank, TokenMeta, MAX_HEADS,
};
use apeiron::token_kn::{KnContext, KnView, TokenKn, MAX_ORDER};
use std::error::Error;
use std::fs::File;
use std::io::{BufWriter, Read, Write};
use std::time::Instant;

/// The add-`alpha` smoothing of every head's conditional, in count units.
const ALPHA: f64 = 1.0;

/// A lift above this overflows the exponential and is clamped; no observed lift is near it.
const EXP_CLAMP: f64 = 50.0;

/// The gate fits on every `FIT_STRIDE`-th tune token; the full tune half evaluates it.
const FIT_STRIDE: u64 = 8;

/// The line-search iterations of the gate fit.
const FIT_ITERS: usize = 8;

/// Candidate caps the recall is reported at.
const RECALL_AT: [usize; 4] = [8, 16, 32, 64];

/// How many recent tokens of a document a cache head offers as candidates.
const CACHE_WINDOW: usize = 1024;

/// The most match heads one run may add to the gate.
const MAX_MATCH: usize = 4;

/// The window `run --cache-window` selects; scoring and tuning read the same value.
static CACHE_WIDTH: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(CACHE_WINDOW);

/// The window count below which a cache-only candidate is not offered; one offers everything.
static CACHE_MIN_COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);

/// The 26 heads: lags, view, side features, and a per-head salt.
static SPECS: [HeadSpec; 26] = [
    spec("t1", &[1], KeyMode::Token, false, false, false, 0x1001),
    spec("t1t2", &[1, 2], KeyMode::Token, false, false, false, 0x1002),
    spec(
        "t1t2t3",
        &[1, 2, 3],
        KeyMode::Token,
        false,
        false,
        false,
        0x1003,
    ),
    spec(
        "t1t2t3t4",
        &[1, 2, 3, 4],
        KeyMode::Token,
        false,
        false,
        false,
        0x1004,
    ),
    spec(
        "t1..t5",
        &[1, 2, 3, 4, 5],
        KeyMode::Token,
        false,
        false,
        false,
        0x1005,
    ),
    spec("t1t3", &[1, 3], KeyMode::Token, false, false, false, 0x1006),
    spec("t1t4", &[1, 4], KeyMode::Token, false, false, false, 0x1007),
    spec("t1t5", &[1, 5], KeyMode::Token, false, false, false, 0x1008),
    spec("t2t4", &[2, 4], KeyMode::Token, false, false, false, 0x1009),
    spec("t2t5", &[2, 5], KeyMode::Token, false, false, false, 0x100A),
    spec("t3t5", &[3, 5], KeyMode::Token, false, false, false, 0x100B),
    spec(
        "t1t2t4",
        &[1, 2, 4],
        KeyMode::Token,
        false,
        false,
        false,
        0x100C,
    ),
    spec(
        "t1t3t5",
        &[1, 3, 5],
        KeyMode::Token,
        false,
        false,
        false,
        0x100D,
    ),
    spec(
        "t2t3t5",
        &[2, 3, 5],
        KeyMode::Token,
        false,
        false,
        false,
        0x100E,
    ),
    spec(
        "t1t2t3t5",
        &[1, 2, 3, 5],
        KeyMode::Token,
        false,
        false,
        false,
        0x100F,
    ),
    spec(
        "t1t2t4t5",
        &[1, 2, 4, 5],
        KeyMode::Token,
        false,
        false,
        false,
        0x1010,
    ),
    spec("shape1", &[1], KeyMode::Shape, false, false, false, 0x1011),
    spec(
        "shape12",
        &[1, 2],
        KeyMode::Shape,
        false,
        false,
        false,
        0x1012,
    ),
    spec("shape2", &[2], KeyMode::Shape, false, false, false, 0x1013),
    spec("first1", &[1], KeyMode::First, false, false, false, 0x1014),
    spec(
        "first12",
        &[1, 2],
        KeyMode::First,
        false,
        false,
        false,
        0x1015,
    ),
    spec("cell+t1", &[1], KeyMode::Token, true, false, false, 0x1016),
    spec(
        "cell+t1t2",
        &[1, 2],
        KeyMode::Token,
        true,
        false,
        false,
        0x1017,
    ),
    spec("pos+t1", &[1], KeyMode::Token, false, true, false, 0x1018),
    spec("doc+t1", &[1], KeyMode::Token, false, false, true, 0x1019),
    spec(
        "doc+t1t2",
        &[1, 2],
        KeyMode::Token,
        false,
        false,
        true,
        0x101A,
    ),
];

/// A `const`-constructible `HeadSpec`.
const fn spec(
    name: &'static str,
    lags: &'static [u8],
    mode: KeyMode,
    cell: bool,
    pos: bool,
    doc: bool,
    seed: u64,
) -> HeadSpec {
    HeadSpec {
        name,
        lags,
        mode,
        cell,
        pos,
        doc,
        seed,
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("pretok") => pretok(&args),
        Some("repeat") => repeat(&args),
        Some("mix") => mix(&args),
        Some("deepcuts") => deepcuts(&args),
        Some("run") => run(&args),
        _ => {
            eprintln!(
                "usage: token_bank pretok --file F --tokenizer T --bytes N --cap V --out O\n\
                 \x20      token_bank repeat --fit F --val V [--tokenizer T]\n\
                 \x20      token_bank mix --fit F --val V --tokenizer T [--kn 3] [--sample 8]\n\
                 \x20      token_bank deepcuts --fit F [--kn 4] [--threads N] [--cuts 2,3,4]
\
                 \x20      token_bank run --fit F --val V --tokenizer T [--heads 24] [--bits 21] \n\
                 \x20                      [--threads N] [--kn 3] [--cache] [--cache-window N] \n\
                 \x20                      [--cache-min-count K] [--audit] [--ladder] [--sweep 8,24]"
            );
            Ok(())
        }
    }
}

/// How much of the val set repeats inside its own document: the bound on any per-document cache.
///
/// Three numbers decide whether a recency cache can pay for itself. The **in-document repeat rate**
/// at order `o` is the fraction of tokens whose `o`-gram already occurred earlier in the same
/// document — those are the tokens a cache can move. The **new-successor rate** is the fraction
/// whose context occurred but whose token did not — the tokens a cache cannot help without
/// generalising. The **posterior-mean bits** replace the global unigram with the document's own
/// counts under a global prior `mu`: `(count + mu·p_global)/(n + mu)`, the exact form a cache expert
/// takes, so its best `mu` is the ceiling of the pure-recency lever.
fn repeat(args: &[String]) -> Result<(), Box<dyn Error>> {
    let mut fit_path = String::new();
    let mut val_path = String::new();
    let mut tokenizer = String::new();
    let mut it = args.iter().skip(2);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--fit" => fit_path.clone_from(value()?),
            "--val" => val_path.clone_from(value()?),
            "--tokenizer" => tokenizer.clone_from(value()?),
            _ => return Err(format!("unknown flag {flag}").into()),
        }
    }
    if fit_path.is_empty() || val_path.is_empty() {
        return Err("repeat needs --fit and --val".into());
    }
    let fit = read_u32s(&fit_path)?;
    let val = read_u32s(&val_path)?;
    let mut vocab = 1u32;
    for &t in fit.iter().chain(val.iter()) {
        if t != u32::MAX {
            vocab = vocab.max(t + 1);
        }
    }
    let bits_per_symbol = 32 - vocab.saturating_sub(1).leading_zeros();
    if bits_per_symbol as usize * 3 > 64 {
        return Err("alphabet too wide to pack three symbols".into());
    }
    // The global unigram from the fit split: the prior every cache posterior backs off to.
    let mut uni = vec![0u64; vocab as usize];
    for &t in &fit {
        if t != u32::MAX {
            uni[t as usize] += 1;
        }
    }
    let fit_total: u64 = uni.iter().sum();
    let p_global = |t: u32| {
        (uni.get(t as usize).copied().unwrap_or(0) as f64 + 1.0)
            / (fit_total as f64 + f64::from(vocab))
    };
    let mus = [10.0f64, 100.0, 1000.0];
    let mut bits_global = 0.0;
    let mut bits_doc = [0.0f64; 3];
    let mut seen = [0u64; 3];
    let mut new_successor = [0u64; 2];
    let mut doc_lens = Vec::new();
    let mut tokens = 0u64;
    let mut sets: [std::collections::HashSet<u64>; 3] = Default::default();
    let mut counts: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
    for doc in val.split(|&t| t == u32::MAX) {
        if doc.is_empty() {
            continue;
        }
        doc_lens.push(doc.len());
        let mut n = 0u32;
        let mut total_mass = 0u64;
        for (i, &y) in doc.iter().enumerate() {
            let prev = if i >= 1 { doc[i - 1] } else { u32::MAX };
            let prev2 = if i >= 2 { doc[i - 2] } else { u32::MAX };
            let pack = |a: u64, b: u64| a << bits_per_symbol | b;
            // The order-1 key exists for every token; higher keys need a full context.
            let keys = [
                u64::from(y),
                if prev == u32::MAX {
                    u64::MAX
                } else {
                    pack(u64::from(prev), u64::from(y))
                },
                if prev2 == u32::MAX {
                    u64::MAX
                } else {
                    pack(pack(u64::from(prev2), u64::from(prev)), u64::from(y))
                },
            ];
            for (order, key) in keys.iter().enumerate() {
                if *key != u64::MAX && sets[order].contains(key) {
                    seen[order] += 1;
                }
            }
            // Context seen at order `o + 1`, successor new: the mass a cache cannot reach without
            // generalising. Read before the insertions, which would make every successor look seen.
            for order in 0..2 {
                if keys[order + 1] == u64::MAX {
                    continue;
                }
                if sets[order].contains(&keys[order]) && !sets[order + 1].contains(&keys[order + 1])
                {
                    new_successor[order] += 1;
                }
            }
            let p0 = p_global(y);
            bits_global -= p0.log2();
            // Predict first, then fold the token: `prev_count` and `total_mass` are the doc's
            // statistics *before* `y`, which is the only causal ordering the measurement can use.
            let prev_count = counts.get(&y).copied().unwrap_or(0);
            for (slot, mu) in bits_doc.iter_mut().zip(mus) {
                let p = (f64::from(prev_count) + mu * p0) / (total_mass as f64 + mu);
                *slot -= p.log2();
            }
            for (order, key) in keys.iter().enumerate() {
                if *key != u64::MAX {
                    sets[order].insert(*key);
                }
            }
            *counts.entry(y).or_insert(0) += 1;
            total_mass += 1;
            n += 1;
        }
        tokens += u64::from(n);
        sets.iter_mut().for_each(std::collections::HashSet::clear);
        counts.clear();
    }
    doc_lens.sort_unstable();
    let pick = |q: f64| doc_lens[(doc_lens.len() as f64 * q) as usize];
    let per_token = |bits: f64| bits / tokens as f64;
    println!(
        "docs {}, tokens {}, vocab {} ({} bits/symbol)",
        doc_lens.len(),
        tokens,
        vocab,
        bits_per_symbol
    );
    println!(
        "doc tokens: mean {:.0}, p10 {}, p50 {}, p90 {}, max {}",
        tokens as f64 / doc_lens.len() as f64,
        pick(0.10),
        pick(0.50),
        pick(0.90),
        doc_lens.last().copied().unwrap_or(0)
    );
    for order in 0..3 {
        println!(
            "in-doc repeat order {}: {:.2}%",
            order + 1,
            100.0 * seen[order] as f64 / tokens as f64
        );
    }
    for order in 0..2 {
        println!(
            "context seen, successor new order {}: {:.2}%",
            order + 2,
            100.0 * new_successor[order] as f64 / tokens as f64
        );
    }
    println!("bits/token: global unigram {:.4}", per_token(bits_global));
    for (slot, mu) in bits_doc.iter().zip(mus) {
        println!(
            "bits/token: doc unigram mu {mu:>6.0} {:.4}  ({:+.4})",
            per_token(*slot),
            per_token(*slot) - per_token(bits_global)
        );
    }
    if !tokenizer.is_empty() {
        let bpe = Bpe::from_tokenizer_json(&tokenizer)?;
        let mut bytes = 0u64;
        for &t in &val {
            if t != u32::MAX {
                bytes += bpe.decode_bytes(&[t])?.len() as u64;
            }
        }
        println!(
            "bytes {} ({:.3} B/tok); best doc-cache bits/byte {:.4} vs global {:.4}",
            bytes,
            bytes as f64 / tokens as f64,
            bits_doc.iter().copied().fold(f64::MAX, f64::min) / bytes as f64,
            bits_global / bytes as f64
        );
    }
    Ok(())
}

/// Encode a byte range of the corpus to `u32` ids, one `u32::MAX` after each document.
fn pretok(args: &[String]) -> Result<(), Box<dyn Error>> {
    let mut file = String::new();
    let mut tokenizer = String::new();
    let mut bytes = 200_000_000u64;
    let mut cap = 32_768u32;
    let mut out = String::new();
    let mut it = args.iter().skip(2);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--file" => file.clone_from(value()?),
            "--tokenizer" => tokenizer.clone_from(value()?),
            "--bytes" => bytes = value()?.parse()?,
            "--cap" => cap = value()?.parse()?,
            "--out" => out.clone_from(value()?),
            _ => return Err(format!("unknown flag {flag}").into()),
        }
    }
    if file.is_empty() || tokenizer.is_empty() || out.is_empty() {
        return Err("pretok needs --file, --tokenizer and --out".into());
    }
    let bpe = Bpe::from_tokenizer_json(&tokenizer)?.with_merge_cap(cap);
    let mut raw = Vec::with_capacity(bytes as usize);
    File::open(&file)?.take(bytes).read_to_end(&mut raw)?;
    let mut writer = BufWriter::new(File::create(&out)?);
    let mut docs = 0u64;
    let mut tokens = 0u64;
    let mut text_bytes = 0u64;
    let mut skipped = 0u64;
    let mut max_id = 0u32;
    let started = Instant::now();
    for doc in raw.split(|&byte| byte == 0) {
        if doc.is_empty() {
            continue;
        }
        let Ok(text) = std::str::from_utf8(doc) else {
            skipped += doc.len() as u64;
            continue;
        };
        let ids = bpe.encode(text)?;
        let count = ids.len() as u64;
        for id in ids {
            max_id = max_id.max(id);
            writer.write_all(&id.to_le_bytes())?;
        }
        writer.write_all(&u32::MAX.to_le_bytes())?;
        docs += 1;
        tokens += count;
        text_bytes += doc.len() as u64;
    }
    writer.flush()?;
    println!(
        "pretok: {docs} docs, {tokens} tokens, {text_bytes} bytes, {skipped} skipped, \
         max id {max_id}, {:.1} MB/s, {:.1}s",
        text_bytes as f64 / 1e6 / started.elapsed().as_secs_f64(),
        started.elapsed().as_secs_f64()
    );
    Ok(())
}

/// The deepest level's context-total distribution: the sizing read for a pruned fit.
///
/// One walk and one table per shard, no pair table. `observations` at a cut is an upper bound on
/// the pair count a [`TokenKn::fit_pruned_parallel`] at that cut would merge, so the cut is chosen
/// from measured numbers before the fit allocates its pairs.
fn deepcuts(args: &[String]) -> Result<(), Box<dyn Error>> {
    let mut fit_path = String::new();
    let mut order = 4usize;
    let mut threads = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
    let mut cuts: Vec<u32> = vec![2, 3, 4, 6, 8, 16, 32];
    let mut it = args.iter().skip(2);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--fit" => fit_path.clone_from(value()?),
            "--kn" => order = value()?.parse()?,
            "--threads" => threads = value()?.parse()?,
            "--cuts" => {
                cuts = value()?
                    .split(',')
                    .map(str::parse)
                    .collect::<Result<Vec<u32>, _>>()?;
            }
            _ => return Err(format!("unknown flag {flag}").into()),
        }
    }
    if fit_path.is_empty() || !(2..=MAX_ORDER).contains(&order) || threads == 0 || cuts.is_empty() {
        return Err("deepcuts needs --fit and an order in 2..=8".into());
    }
    let fit = read_u32s(&fit_path)?;
    let mut vocab = 1u32;
    for &token in &fit {
        if token != u32::MAX {
            vocab = vocab.max(token + 1);
        }
    }
    let ranges = doc_ranges(&fit);
    let docs: Vec<&[u32]> = ranges.iter().map(|&(a, b)| &fit[a..b]).collect();
    let kn = TokenKn::with_shards(
        order,
        vocab,
        apeiron::token_kn::DEFAULT_ALPHA,
        apeiron::token_kn::DEFAULT_DISCOUNT,
        threads,
    )
    .ok_or("KN order outside the domain")?;
    println!(
        "deepcuts: order {order}, {} docs, {vocab} symbols, {} tokens",
        docs.len(),
        fit.len() - docs.len()
    );
    let started = Instant::now();
    let report = kn
        .deepest_context_cuts(&docs, threads, &cuts)
        .ok_or("deepcuts token outside the alphabet")?;
    for (cut, contexts, observations) in report {
        println!("cut {cut:>3}: {contexts} contexts, {observations} observations");
    }
    println!("deepcuts: {:.1}s", started.elapsed().as_secs_f64());
    Ok(())
}

/// The bucket a context's deepest observed successor count belongs to.
///
/// Six buckets: unseen, one, two to three, four to seven, eight to fifteen, sixteen and up. The
/// mixture weight per bucket is what lets a sparse context trust the low orders and a dense one
/// trust the high orders.
fn depth_bucket(total: u32) -> usize {
    match total {
        0 => 0,
        1 => 1,
        2..=3 => 2,
        4..=7 => 3,
        8..=15 => 4,
        _ => 5,
    }
}

/// Score the fold as a fitted convex mixture of its own per-depth reads.
///
/// The recursive KN weights are fixed by the counts; this arm chooses the weights on the val
/// tuning half by EM over a token sample and scores the other half, so the number is held out. A
/// convex combination of normalized components is normalized, so no candidate set is needed: every
/// token in the alphabet is covered, unlike the gate over bank hits.
fn mix(args: &[String]) -> Result<(), Box<dyn Error>> {
    let mut fit_path = String::new();
    let mut val_path = String::new();
    let mut tokenizer = String::new();
    let mut order = 3usize;
    let mut sample = 8usize;
    let mut threads = 1usize;
    let mut it = args.iter().skip(2);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--fit" => fit_path.clone_from(value()?),
            "--val" => val_path.clone_from(value()?),
            "--tokenizer" => tokenizer.clone_from(value()?),
            "--kn" => order = value()?.parse()?,
            "--sample" => sample = value()?.parse()?,
            "--threads" => threads = value()?.parse()?,
            _ => return Err(format!("unknown flag {flag}").into()),
        }
    }
    if fit_path.is_empty() || val_path.is_empty() || tokenizer.is_empty() {
        return Err("mix needs --fit, --val and --tokenizer".into());
    }
    if order == 0 || order > apeiron::token_kn::MAX_ORDER {
        return Err("--kn outside 1..=8".into());
    }
    let fit = read_u32s(&fit_path)?;
    let val = read_u32s(&val_path)?;
    let mut vocab = 1u32;
    for &token in fit.iter().chain(val.iter()) {
        if token != u32::MAX {
            vocab = vocab.max(token + 1);
        }
    }
    let bpe = Bpe::from_tokenizer_json(&tokenizer)?;
    let mut len = vec![0u8; vocab as usize];
    for id in 0..vocab {
        len[id as usize] = u8::try_from(bpe.decode_bytes(&[id])?.len())?;
    }

    let fit_ranges = doc_ranges(&fit);
    let fit_docs: Vec<&[u32]> = fit_ranges.iter().map(|&(a, b)| &fit[a..b]).collect();
    let mut kn = TokenKn::with_shards(
        order,
        vocab,
        apeiron::token_kn::DEFAULT_ALPHA,
        apeiron::token_kn::DEFAULT_DISCOUNT,
        threads,
    )
    .ok_or("KN order outside its domain")?;
    let phase = Instant::now();
    kn.fit_parallel(&fit_docs, threads)
        .ok_or("KN fit token outside the alphabet")?;
    kn.derive_discounts();
    println!(
        "kn order {order}: {} tokens, {:?} entries, discounts {:?}, {:.1}s",
        kn.total(),
        kn.table_len(),
        (1..order)
            .map(|depth| kn
                .discounts(depth)
                .map(|d| d.map(|d| (d * 1000.0).round() / 1000.0)))
            .collect::<Vec<_>>(),
        phase.elapsed().as_secs_f64()
    );

    let val_ranges = doc_ranges(&val);
    let val_tokens: u64 = val_ranges.iter().map(|&(a, b)| (b - a) as u64).sum();
    let mut tune_ranges = Vec::new();
    let mut score_ranges = Vec::new();
    let mut seen = 0u64;
    for &(a, b) in &val_ranges {
        if seen < val_tokens / 2 {
            tune_ranges.push((a, b));
        } else {
            score_ranges.push((a, b));
        }
        seen += (b - a) as u64;
    }

    // The tune sample: the per-depth reads of every `sample`-th token and its bucket.
    let depth_count = order;
    let buckets = 6usize;
    let mut samples: Vec<([f64; MAX_ORDER], usize)> = Vec::new();
    let mut ctx = KnContext::default();
    let phase = Instant::now();
    for &(a, b) in &tune_ranges {
        ctx.reset();
        for (i, &token) in val[a..b].iter().enumerate() {
            if i % sample == 0 {
                let view = kn.view(&ctx);
                let reads = kn
                    .reads_view(&view, token)
                    .ok_or("token outside the alphabet")?;
                samples.push((reads, depth_bucket(view.deepest_total())));
            }
            ctx.advance(token, kn.order(), kn.vocab());
        }
    }
    println!(
        "tune sample: {} tokens of {} ({:.1}s)",
        samples.len(),
        val_tokens / 2,
        phase.elapsed().as_secs_f64()
    );

    // EM for the mixture weights. The responsibilities sum to one over the depths, so the update
    // keeps every weight non-negative and the vector on the simplex.
    let em = |samples: &[([f64; MAX_ORDER], usize)], bucket: Option<usize>| {
        let mut weight = vec![vec![0.0; depth_count]; buckets];
        for row in &mut weight {
            row[depth_count - 1] = 1.0;
        }
        for _ in 0..64 {
            let mut sum = vec![vec![0.0; depth_count]; buckets];
            let mut count = vec![0usize; buckets];
            for (reads, slot) in samples {
                let index = bucket.unwrap_or(*slot);
                if bucket.is_some() && index != bucket.unwrap() {
                    continue;
                }
                let w = &weight[index];
                let p: f64 = (0..depth_count).map(|d| w[d] * reads[d]).sum();
                for d in 0..depth_count {
                    sum[index][d] += w[d] * reads[d] / p;
                }
                count[index] += 1;
            }
            for index in 0..buckets {
                if count[index] == 0 {
                    continue;
                }
                for d in 0..depth_count {
                    weight[index][d] = sum[index][d] / count[index] as f64;
                }
            }
        }
        weight
    };
    let global = em(&samples, Some(0));
    let per_bucket = em(&samples, None);
    let show = |w: &[f64]| {
        w.iter()
            .map(|v| format!("{v:.4}"))
            .collect::<Vec<_>>()
            .join(" ")
    };
    println!("mixture weight (global): {}", show(&global[0]));
    for (bucket, w) in per_bucket.iter().enumerate() {
        println!("mixture weight (bucket {bucket}): {}", show(w));
    }

    let mut bits = [0.0f64; 3];
    let mut bytes = 0u64;
    let mut tokens = 0u64;
    for &(a, b) in &score_ranges {
        ctx.reset();
        for &token in &val[a..b] {
            let view = kn.view(&ctx);
            let reads = kn
                .reads_view(&view, token)
                .ok_or("token outside the alphabet")?;
            let bucket = depth_bucket(view.deepest_total());
            let mixture = |w: &[f64]| -> f64 { (0..depth_count).map(|d| w[d] * reads[d]).sum() };
            bits[0] -= reads[depth_count - 1].log2();
            bits[1] -= mixture(&global[0]).log2();
            bits[2] -= mixture(&per_bucket[bucket]).log2();
            bytes += u64::from(len[token as usize]);
            tokens += 1;
            ctx.advance(token, kn.order(), kn.vocab());
        }
    }
    println!(
        "score: {tokens} tokens, {bytes} bytes\n  kn base     {:.4}\n  global mix  {:.4}\n  bucket mix  {:.4}",
        bits[0] / bytes as f64,
        bits[1] / bytes as f64,
        bits[2] / bytes as f64
    );
    Ok(())
}

fn run(args: &[String]) -> Result<(), Box<dyn Error>> {
    let mut fit_path = String::new();
    let mut val_path = String::new();
    let mut tokenizer = String::new();
    let mut heads = 24usize;
    let mut bits = 21u32;
    let mut sample = 8usize;
    let mut threads = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
    let mut ladder = false;
    let mut sweep: Vec<usize> = Vec::new();
    let mut kn_order = 0usize;
    let mut kn_min_total = 1u32;
    let mut kn_deep_min_total = 1u32;
    let mut cache_flag = false;
    let mut cache_window = CACHE_WINDOW;
    let mut cache_min_count = 1usize;
    let mut match_orders: Vec<usize> = Vec::new();
    let mut match_bits = 22u32;
    let mut audit = false;
    let mut it = args.iter().skip(2);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--fit" => fit_path.clone_from(value()?),
            "--val" => val_path.clone_from(value()?),
            "--tokenizer" => tokenizer.clone_from(value()?),
            "--heads" => heads = value()?.parse()?,
            "--bits" => bits = value()?.parse()?,
            "--sample" => sample = value()?.parse()?,
            "--threads" => threads = value()?.parse()?,
            "--kn" => kn_order = value()?.parse()?,
            "--kn-min-total" => kn_min_total = value()?.parse()?,
            "--kn-deep-min-total" => kn_deep_min_total = value()?.parse()?,
            "--cache" => cache_flag = true,
            "--cache-window" => cache_window = value()?.parse()?,
            "--cache-min-count" => cache_min_count = value()?.parse()?,
            "--match" => {
                match_orders = value()?
                    .split(',')
                    .map(str::parse)
                    .collect::<Result<Vec<usize>, _>>()?;
            }
            "--match-bits" => match_bits = value()?.parse()?,
            "--audit" => audit = true,
            "--ladder" => ladder = true,
            "--sweep" => {
                sweep = value()?
                    .split(',')
                    .map(str::parse)
                    .collect::<Result<Vec<usize>, _>>()?;
            }
            _ => return Err(format!("unknown flag {flag}").into()),
        }
    }
    if fit_path.is_empty() || val_path.is_empty() || tokenizer.is_empty() {
        return Err("run needs --fit, --val and --tokenizer".into());
    }
    if !(2..=MAX_HEADS).contains(&heads) || sample == 0 || threads == 0 {
        return Err("heads outside 2..=26, sample 0, or threads 0".into());
    }
    if kn_order > 8 {
        return Err("--kn outside 0..=8".into());
    }
    if kn_min_total == 0 || kn_deep_min_total == 0 {
        return Err("--kn-min-total and --kn-deep-min-total must be at least 1".into());
    }
    if cache_flag && (ladder || !sweep.is_empty()) {
        return Err("--cache replaces the per-head sweep; run it without --sweep/--ladder".into());
    }
    if !match_orders.is_empty() && (ladder || !sweep.is_empty()) {
        return Err("--match adds a gate head; run it without --sweep/--ladder".into());
    }
    if match_orders.len() > MAX_MATCH {
        return Err(format!("--match takes at most {MAX_MATCH} orders").into());
    }
    if match_orders.iter().any(|&order| !(2..=16).contains(&order)) {
        return Err("--match orders outside 2..=16".into());
    }
    if cache_window == 0 {
        return Err("--cache-window must be positive".into());
    }
    if cache_min_count == 0 {
        return Err("--cache-min-count must be positive".into());
    }
    CACHE_WIDTH.store(cache_window, std::sync::atomic::Ordering::Relaxed);
    CACHE_MIN_COUNT.store(cache_min_count, std::sync::atomic::Ordering::Relaxed);
    let cache = if cache_flag { Some(heads) } else { None };
    let gate_heads = heads + usize::from(cache.is_some()) + match_orders.len();
    if gate_heads > MAX_HEADS {
        return Err(format!(
            "--heads {heads} with --cache and {} match heads needs at most {MAX_HEADS} gate heads",
            match_orders.len()
        )
        .into());
    }
    sweep.sort_unstable();
    if let Some(&largest) = sweep.last() {
        if largest > heads || largest < 2 {
            return Err(format!("sweep {largest} outside 2..={heads}; raise --heads").into());
        }
    }
    let bpe = Bpe::from_tokenizer_json(&tokenizer)?;
    let fit = read_u32s(&fit_path)?;
    let val = read_u32s(&val_path)?;
    let max_id = fit
        .iter()
        .chain(val.iter())
        .filter(|&&token| token != u32::MAX)
        .copied()
        .max()
        .unwrap_or(0);
    let vocab = max_id
        .checked_add(1)
        .ok_or("the token stream has no room for a vocabulary")?;
    if bpe.vocab_size() < vocab as usize {
        return Err(format!(
            "tokenizer has {} ids, stream needs {vocab}",
            bpe.vocab_size()
        )
        .into());
    }
    let mut meta = TokenMeta::new();
    for id in 0..vocab {
        let bytes = bpe.decode_bytes(&[id])?;
        meta.push(&bytes);
    }
    let fit_ranges = doc_ranges(&fit);
    let val_ranges = doc_ranges(&val);
    let fit_tokens = fit_ranges.iter().map(|(a, b)| (b - a) as u64).sum::<u64>();
    let val_tokens = val_ranges.iter().map(|(a, b)| (b - a) as u64).sum::<u64>();
    if ladder && heads < 25 {
        return Err("--ladder needs --heads 25 or 26".into());
    }
    let mut specs: Vec<HeadSpec> = SPECS.iter().copied().take(heads).collect();
    if ladder {
        // Replace the two document heads with non-document directions, so a zero weight is not
        // confounded by the corpus's already-closed document class.
        specs[24] = spec(
            "t1..t6",
            &[1, 2, 3, 4, 5, 6],
            KeyMode::Token,
            false,
            false,
            false,
            0x101B,
        );
        if heads > 25 {
            specs[25] = spec(
                "t2..t6",
                &[2, 3, 4, 5, 6],
                KeyMode::Token,
                false,
                false,
                false,
                0x101C,
            );
        }
    }
    let mut bank = TokenBank::new(vocab, meta, specs, bits)
        .ok_or("bank parameters outside the documented domain")?;
    println!(
        "vocab {vocab}, fit {:.1} MB / {:.1}M tokens, val {:.1} MB / {:.1}M tokens, heads {heads}, \
         bits {bits}, tables {:.2} GB",
        fit_tokens as f64 * 4.0 / 1e6,
        fit_tokens as f64 / 1e6,
        val_tokens as f64 * 4.0 / 1e6,
        val_tokens as f64 / 1e6,
        bank.table_bytes() as f64 / 1e9
    );

    let fit_docs: Vec<&[u32]> = fit_ranges.iter().map(|&(a, b)| &fit[a..b]).collect();
    let started = Instant::now();
    bank.fit_parallel(&fit_docs, threads)
        .ok_or("fit token outside the alphabet")?;
    let fit_seconds = started.elapsed().as_secs_f64();
    println!(
        "fit {:.1}s, {:.2}M tok/s, {} threads",
        fit_seconds,
        fit_tokens as f64 / 1e6 / fit_seconds,
        threads.min(heads)
    );

    // The match heads: one sequential pass over the fit documents each, keeping the last
    // occurrence of every context.
    let mut matches: Vec<MatchHead> = Vec::with_capacity(match_orders.len());
    for &order in &match_orders {
        let mut head = MatchHead::new(order, match_bits)
            .ok_or("match order outside 2..=16 or bits outside 12..=26")?;
        let phase = Instant::now();
        head.fit(&fit, &fit_ranges);
        println!(
            "match {order}: {} slots, {:.1} MB, {:.1}s",
            1usize << match_bits,
            head.table_bytes() as f64 / 1e6,
            phase.elapsed().as_secs_f64()
        );
        matches.push(head);
    }

    // The Kneser–Ney base, when asked for: the same fit documents, one sequential fold.
    let kn = if kn_order == 0 {
        None
    } else {
        let mut kn = TokenKn::with_shards(
            kn_order,
            vocab,
            apeiron::token_kn::DEFAULT_ALPHA,
            apeiron::token_kn::DEFAULT_DISCOUNT,
            threads,
        )
        .ok_or("KN order outside the packing domain")?;
        let phase = Instant::now();
        kn.fit_pruned_parallel(&fit_docs, threads, kn_deep_min_total)
            .ok_or("KN fit token outside the alphabet")?;
        kn.derive_discounts();
        kn.set_min_total(kn_min_total);
        println!(
            "kn order {kn_order}: {} tokens, {:?} entries, discounts {:?}, {:.1}s",
            kn.total(),
            kn.table_len(),
            (1..kn_order)
                .map(|depth| {
                    kn.discounts(depth)
                        .map(|d| d.map(|d| (d * 1000.0).round() / 1000.0))
                })
                .collect::<Vec<_>>(),
            phase.elapsed().as_secs_f64()
        );
        println!("kn min total: {kn_min_total}, deepest fit cut: {kn_deep_min_total}");
        for depth in 1..kn_order {
            if let Some(stats) = kn.level_stats(depth) {
                println!(
                    "kn level {depth}: {} contexts ({} once, {} twice, {} more), {} pairs; \
                     >=2: {} ctx / {} pairs, >=3: {} ctx / {} pairs, >=4: {} ctx / {} pairs",
                    stats.contexts,
                    stats.once,
                    stats.twice,
                    stats.more,
                    stats.pairs,
                    stats.contexts_ge2,
                    stats.pairs_ge2,
                    stats.contexts_ge3,
                    stats.pairs_ge3,
                    stats.contexts_ge4,
                    stats.pairs_ge4
                );
            }
        }
        Some(kn)
    };
    let kn_ref = kn.as_ref();
    println!(
        "base: {}",
        match kn_order {
            0 => "add-one unigram".to_string(),
            order => format!("token {order}-gram Kneser-Ney"),
        }
    );

    // The first half of the val documents tunes the gate; the second half is the report.
    let tune_target = val_tokens / 2;
    let mut tune_ranges = Vec::new();
    let mut score_ranges = Vec::new();
    let mut seen = 0u64;
    for &(a, b) in &val_ranges {
        if seen < tune_target {
            tune_ranges.push((a, b));
        } else {
            score_ranges.push((a, b));
        }
        seen += (b - a) as u64;
    }

    if !sweep.is_empty() {
        let unigram_lambda = vec![0.0; 1];
        let unigram = score_pass(
            &bank,
            &val,
            &tune_ranges,
            &unigram_lambda,
            kn_ref,
            cache,
            &matches,
            &fit,
            sample,
            false,
            threads,
        );
        let uni_bb = unigram.bits_gate / unigram.bytes as f64;
        let mut last = None;
        for &prefix in &sweep {
            let mut lambda = vec![0.0; prefix];
            let tune_cache = sample_tune(
                &bank,
                &val,
                &tune_ranges,
                prefix,
                kn_ref,
                cache,
                &matches,
                &fit,
                FIT_STRIDE,
                threads,
            );
            println!(
                "  tune cache {:.1} MB over {} sampled tokens",
                (tune_cache.p0.len() + tune_cache.g.len()) as f64 * 4.0 / 1e6,
                tune_cache.spans.len()
            );
            let used = fit_gate(&tune_cache, &mut lambda, threads);
            let tune = score_pass(
                &bank,
                &val,
                &tune_ranges,
                &lambda,
                kn_ref,
                cache,
                &matches,
                &fit,
                sample,
                false,
                threads,
            );
            let score = score_pass(
                &bank,
                &val,
                &score_ranges,
                &lambda,
                kn_ref,
                cache,
                &matches,
                &fit,
                sample,
                true,
                threads,
            );
            let opinion = jacobi(score.opinion, prefix);
            let signal = jacobi(score.signal, prefix);
            println!(
                "sweep {prefix}: unigram {uni_bb:.4}, equal {:.4}, fitted tune {:.4}, \
                 fitted score {:.4}, coverage {:.3}, recall@8 {:.3}, erank {:.2}/{:.2}, \
                 sum lambda {:.3}, {used} samples",
                score.bits_eq / score.bytes as f64,
                tune.bits_gate / tune.bytes as f64,
                score.bits_gate / score.bytes as f64,
                score.covered as f64 / score.tokens as f64,
                score.recall[0] as f64 / score.tokens as f64,
                erank(&opinion, prefix, false),
                erank(&signal, prefix, false),
                lambda.iter().sum::<f64>(),
            );
            last = Some((prefix, lambda, score));
        }
        if let Some((prefix, lambda, score)) = last {
            print_detail(&bank, prefix, &lambda, &score, sample, 0);
        }
        return Ok(());
    }

    // The base fold's own score is the reference the cache is measured against. It costs one
    // full scored pass; `--audit` reports it alongside the gate diagnostics.
    if audit {
        if let Some(kn) = kn_ref {
            let phase = Instant::now();
            let base = score_pass(
                &bank,
                &val,
                &score_ranges,
                &[],
                Some(kn),
                cache,
                &matches,
                &fit,
                sample,
                false,
                threads,
            );
            println!(
                "kn base: {:.4} b/B over {:.2}M tokens ({:.1}s)",
                base.bits_gate / base.bytes as f64,
                base.tokens as f64 / 1e6,
                phase.elapsed().as_secs_f64()
            );
        }
    }

    // The two diagnostic passes below evaluate the untuned and equal-weight gates on the tune
    // half. Each is a full pass over that half at the same cost as the scored read, and neither
    // changes the fit or the reported number; `--audit` runs them for a paper trail.
    let mut lambda = vec![0.0; gate_heads];
    if audit {
        let eq_share = 1.0 / (gate_heads - 1) as f64;
        let phase = Instant::now();
        let tune = score_pass(
            &bank,
            &val,
            &tune_ranges,
            &lambda,
            kn_ref,
            cache,
            &matches,
            &fit,
            sample,
            false,
            threads,
        );
        println!(
            "tune base (lambda 0): {:.4} b/B over {:.2}M tokens ({:.1}s)",
            tune.bits_gate / tune.bytes as f64,
            tune.tokens as f64 / 1e6,
            phase.elapsed().as_secs_f64()
        );
        let mut equal = vec![0.0; gate_heads];
        equal[0] = 1.0;
        for weight in equal.iter_mut().take(gate_heads).skip(1) {
            *weight = eq_share;
        }
        let tune = score_pass(
            &bank,
            &val,
            &tune_ranges,
            &equal,
            kn_ref,
            cache,
            &matches,
            &fit,
            sample,
            false,
            threads,
        );
        println!(
            "tune equal: {:.4} b/B over {:.2}M tokens ({:.1}s)",
            tune.bits_gate / tune.bytes as f64,
            tune.tokens as f64 / 1e6,
            phase.elapsed().as_secs_f64()
        );
    }

    let phase = Instant::now();
    let tune_cache = sample_tune(
        &bank,
        &val,
        &tune_ranges,
        gate_heads,
        kn_ref,
        cache,
        &matches,
        &fit,
        FIT_STRIDE,
        threads,
    );
    println!(
        "tune cache: {:.1} MB over {} sampled tokens ({:.1}s)",
        (tune_cache.p0.len() + tune_cache.g.len()) as f64 * 4.0 / 1e6,
        tune_cache.spans.len(),
        phase.elapsed().as_secs_f64()
    );
    let phase = Instant::now();
    let used = fit_gate(&tune_cache, &mut lambda, threads);
    println!(
        "fit: {} sampled tokens, lambda {} ({:.1}s)",
        used,
        lambda
            .iter()
            .map(|weight| format!("{weight:.3}"))
            .collect::<Vec<_>>()
            .join(" "),
        phase.elapsed().as_secs_f64()
    );
    // The tune-half holdout check: the same fitted weights on the documents the gate was fitted
    // on, which is a different pass from the report half. `--audit` only.
    if audit {
        let phase = Instant::now();
        let tune = score_pass(
            &bank,
            &val,
            &tune_ranges,
            &lambda,
            kn_ref,
            cache,
            &matches,
            &fit,
            sample,
            false,
            threads,
        );
        println!(
            "tune fitted: {:.4} b/B over {:.2}M tokens ({:.1}s)",
            tune.bits_gate / tune.bytes as f64,
            tune.tokens as f64 / 1e6,
            phase.elapsed().as_secs_f64()
        );
    }

    let phase = Instant::now();
    let score = score_pass(
        &bank,
        &val,
        &score_ranges,
        &lambda,
        kn_ref,
        cache,
        &matches,
        &fit,
        sample,
        true,
        threads,
    );
    println!(
        "score pass: {:.1}s, {:.4} b/B",
        phase.elapsed().as_secs_f64(),
        score.bits_gate / score.bytes as f64
    );

    print_detail(&bank, gate_heads, &lambda, &score, sample, matches.len());
    Ok(())
}

/// The full report for one prefix: bits per byte, recall, rank, and per-head weights.
fn print_detail(
    bank: &TokenBank,
    heads: usize,
    lambda: &[f64],
    score: &Stats,
    sample: usize,
    matches: usize,
) {
    let bytes = score.bytes as f64;
    println!(
        "\nscore: {:.1}M tokens, {:.1} MB, coverage {:.3}, candidates/token {:.1}",
        score.tokens as f64 / 1e6,
        bytes / 1e6,
        score.covered as f64 / score.tokens as f64,
        score.cands as f64 / score.tokens as f64
    );
    print!("recall@");
    for (i, m) in RECALL_AT.iter().enumerate() {
        print!(
            "{m} {:.3}{}",
            score.recall[i] as f64 / score.tokens as f64,
            if i + 1 == RECALL_AT.len() { "\n" } else { ", " }
        );
    }
    println!("\nb/B:");
    println!("  base          {:.4}", score.bits_uni / bytes);
    println!("  bigram        {:.4}", score.bits_bi / bytes);
    println!("  equal gate    {:.4}", score.bits_eq / bytes);
    println!("  fitted gate   {:.4}", score.bits_gate / bytes);
    let best = (0..heads)
        .min_by(|&a, &b| {
            score.bits_single[a]
                .partial_cmp(&score.bits_single[b])
                .expect("finite")
        })
        .expect("a head");
    println!(
        "  best single   {:.4}  ({}, 1/{} sample)",
        score.bits_single[best] / score.single_bytes.max(1) as f64,
        name_of(bank, best, heads, matches),
        sample
    );

    let opinion = jacobi(score.opinion, heads);
    let signal = jacobi(score.signal, heads);
    println!(
        "\nrank over {} sampled tokens ({} gate directions):",
        score.rank_tokens, heads
    );
    print!(
        "  opinion erank {:.2} (energy {:.2});",
        erank(&opinion, heads, false),
        erank(&opinion, heads, true)
    );
    for k in [1usize, 2, 4, 8, 12, 16, 24] {
        if k <= heads {
            print!(" e@{k} {:.2}", cumulative(&opinion, heads, k));
        }
    }
    println!();
    print!(
        "  signal  erank {:.2} (energy {:.2});",
        erank(&signal, heads, false),
        erank(&signal, heads, true)
    );
    for k in [1usize, 2, 4, 8, 12, 16, 24] {
        if k <= heads {
            print!(" e@{k} {:.2}", cumulative(&signal, heads, k));
        }
    }
    println!("\n  opinion eigenvalues:");
    for (i, value) in opinion.iter().take(heads).enumerate() {
        print!(" {i}:{value:.3}");
    }
    println!();
    println!("per-head (val coverage, fitted weight):");
    for head in 0..heads {
        println!(
            "  {:<11} covered {:6.2}%  lambda {:+.4}",
            name_of(bank, head, heads, matches),
            100.0 * score.covered_by[head] as f64 / score.tokens as f64,
            lambda[head]
        );
    }
}

/// The head's name; indices past the bank are the cache slot and the match heads.
fn name_of(bank: &TokenBank, head: usize, gate: usize, matches: usize) -> &str {
    if let Some(spec) = bank.heads().get(head) {
        return spec.name;
    }
    if matches > 0 && head >= gate - matches {
        return "match";
    }
    "doc cache"
}

/// Accumulated counts and bit sums for one pass.
struct Stats {
    tokens: u64,
    bytes: u64,
    bits_uni: f64,
    bits_bi: f64,
    bits_eq: f64,
    bits_gate: f64,
    covered: u64,
    covered_by: [u64; MAX_HEADS],
    recall: [u64; 4],
    bits_single: [f64; MAX_HEADS],
    single_bytes: u64,
    opinion: [[f64; MAX_HEADS]; MAX_HEADS],
    signal: [[f64; MAX_HEADS]; MAX_HEADS],
    rank_tokens: u64,
    /// Candidate rows scored, summed over tokens: the read's support size.
    cands: u64,
}

impl Stats {
    fn new() -> Self {
        Self {
            tokens: 0,
            bytes: 0,
            bits_uni: 0.0,
            bits_bi: 0.0,
            bits_eq: 0.0,
            bits_gate: 0.0,
            covered: 0,
            covered_by: [0; MAX_HEADS],
            recall: [0; 4],
            bits_single: [0.0; MAX_HEADS],
            single_bytes: 0,
            opinion: [[0.0; MAX_HEADS]; MAX_HEADS],
            signal: [[0.0; MAX_HEADS]; MAX_HEADS],
            rank_tokens: 0,
            cands: 0,
        }
    }

    /// Add another pass's counts, including the rank covariance.
    fn merge(&mut self, other: &Self) {
        self.tokens += other.tokens;
        self.bytes += other.bytes;
        self.bits_uni += other.bits_uni;
        self.bits_bi += other.bits_bi;
        self.bits_eq += other.bits_eq;
        self.bits_gate += other.bits_gate;
        self.covered += other.covered;
        self.single_bytes += other.single_bytes;
        self.rank_tokens += other.rank_tokens;
        self.cands += other.cands;
        for (mine, theirs) in self.covered_by.iter_mut().zip(other.covered_by) {
            *mine += theirs;
        }
        for (mine, theirs) in self.recall.iter_mut().zip(other.recall) {
            *mine += theirs;
        }
        for (mine, theirs) in self.bits_single.iter_mut().zip(other.bits_single) {
            *mine += theirs;
        }
        for head in 0..MAX_HEADS {
            for other_head in 0..MAX_HEADS {
                self.opinion[head][other_head] += other.opinion[head][other_head];
                self.signal[head][other_head] += other.signal[head][other_head];
            }
        }
    }
}

/// The candidate set and the per-head evidence of the current context.
struct Frame {
    cand: Vec<u32>,
    p0: Vec<f64>,
    counts: Vec<[u16; MAX_HEADS]>,
    sums: [u64; MAX_HEADS],
    g: Vec<[f64; MAX_HEADS]>,
    lift: Vec<f64>,
}

impl Frame {
    fn new() -> Self {
        Self {
            cand: Vec::with_capacity(512),
            p0: Vec::with_capacity(512),
            counts: vec![[0; MAX_HEADS]; 512],
            sums: [0; MAX_HEADS],
            g: vec![[0.0; MAX_HEADS]; 512],
            lift: vec![0.0; 512],
        }
    }
}

/// The base distribution a read backs off to.
#[derive(Clone, Copy)]
#[allow(
    clippy::large_enum_variant,
    reason = "the view is built once per token and `Base` is `Copy`; boxing the variant would \
              put a heap allocation on the read path"
)]
enum Base<'a> {
    /// The add-one unigram.
    Uni,
    /// The token Kneser–Ney read under a frozen context view.
    Kn(&'a TokenKn, KnView),
}

impl Base<'_> {
    /// The base probability of `token`.
    fn prob(self, bank: &TokenBank, token: u32) -> f64 {
        match self {
            Base::Uni => bank.unigram(token).unwrap_or(0.0),
            Base::Kn(kn, view) => kn.read_view(&view, token).unwrap_or(0.0),
        }
    }
}

/// The match heads and the position they read.
#[derive(Clone, Copy)]
struct MatchLocus<'a> {
    heads: &'a [MatchHead],
    /// The stream the tables were fitted on, read to verify a stored context.
    fit: &'a [u32],
    /// The document being scored.
    doc: &'a [u32],
    /// The position in `doc`; the context ends here.
    t: usize,
    /// The gate slot of the first match head.
    slot0: usize,
}

/// Fill `frame` from `ctx`, reading only the first `heads` heads.
///
/// Returns each match head's prediction, in head order, for the coverage report.
#[allow(
    clippy::large_types_passed_by_value,
    clippy::too_many_arguments,
    reason = "`Base` is `Copy` and 400 bytes; the read path passes it by value and copies no \
              allocation, and the shard, the head set and the locus are separate state pieces"
)]
fn fill(
    bank: &TokenBank,
    ctx: &Context,
    hits: &mut Vec<Hit>,
    frame: &mut Frame,
    heads: usize,
    cache: Option<(&DocCache, usize)>,
    locus: Option<MatchLocus<'_>>,
    base: Base<'_>,
) -> [Option<Match>; MAX_MATCH] {
    bank.query_at(ctx, hits);
    frame.cand.clear();
    for hit in hits.iter() {
        if (hit.head as usize) < heads {
            frame.cand.push(hit.tok);
        }
    }
    // A match head offers the continuation of the last occurrence of the context. The cache
    // offers the document's own recent window, because a conditional model cannot enumerate the
    // successors of the current context.
    let mut found = [None; MAX_MATCH];
    if let Some(locus) = locus {
        for (offset, head) in locus.heads.iter().take(MAX_MATCH).enumerate() {
            found[offset] = head.query(locus.fit, locus.doc, locus.t);
            if let Some(hit) = found[offset] {
                frame.cand.push(hit.token);
            }
        }
    }
    if let Some((doc, _)) = cache {
        frame.cand.extend(doc.recent());
    }
    frame.cand.sort_unstable();
    frame.cand.dedup();
    let mut m = frame.cand.len();
    // The row arrays start at the default window's size; a wider `--cache-window` grows them to
    // the candidate count so the fixed-capacity fast path stays for the default.
    if frame.counts.len() < m {
        frame.counts.resize(m, [0; MAX_HEADS]);
        frame.g.resize(m, [0.0; MAX_HEADS]);
        frame.lift.resize(m, 0.0);
    }
    for ci in 0..m {
        frame.counts[ci] = [0; MAX_HEADS];
        frame.g[ci] = [0.0; MAX_HEADS];
    }
    for hit in hits.iter() {
        if (hit.head as usize) < heads {
            if let Ok(ci) = frame.cand.binary_search(&hit.tok) {
                frame.counts[ci][hit.head as usize] = hit.cnt;
            }
        }
    }
    if let Some((doc, slot)) = cache {
        for ci in 0..m {
            frame.counts[ci][slot] = doc.count(frame.cand[ci]);
        }
        // A window of a thousand tokens offers a long tail of singletons. `--cache-min-count`
        // drops a candidate that only the cache supports and whose window count is below the
        // threshold; a bank or match hit is always kept. The head's sum is then the mass of the
        // retained candidates, which is the support it actually scores.
        let min_count = CACHE_MIN_COUNT
            .load(std::sync::atomic::Ordering::Relaxed)
            .min(usize::from(u16::MAX)) as u16;
        if min_count > 1 {
            let mut keep = 0;
            for ci in 0..m {
                let mut other = 0u32;
                for head in 0..heads {
                    if head != slot {
                        other += u32::from(frame.counts[ci][head]);
                    }
                }
                if other > 0 || frame.counts[ci][slot] >= min_count {
                    if keep != ci {
                        frame.cand[keep] = frame.cand[ci];
                        frame.counts[keep] = frame.counts[ci];
                    }
                    keep += 1;
                }
            }
            m = keep;
            frame.cand.truncate(m);
        }
    }
    if let Some(locus) = locus {
        for (offset, hit) in found.iter().enumerate() {
            let Some(hit) = hit else { continue };
            if let Ok(ci) = frame.cand.binary_search(&hit.token) {
                frame.counts[ci][locus.slot0 + offset] = u16::try_from(hit.run).unwrap_or(u16::MAX);
            }
        }
    }
    frame.p0.clear();
    for ci in 0..m {
        frame.p0.push(base.prob(bank, frame.cand[ci]));
    }
    frame.sums = [0; MAX_HEADS];
    for ci in 0..m {
        for head in 0..heads {
            frame.sums[head] += u64::from(frame.counts[ci][head]);
        }
    }
    // Every head's denominator is the mass of its own candidate set. For the cache that set is the
    // recent window, so the sum over candidates is a local frequency, not a document frequency;
    // the document total was measured worse at 200 MB with the same 24 bank heads (1.6924, lambda
    // +0.036, against 1.6803, lambda +0.114), because it dilutes a local signal by the whole
    // document.
    for ci in 0..m {
        let unit = frame.p0[ci];
        for head in 0..heads {
            let total = frame.sums[head] as f64;
            if total > 0.0 {
                let smoothed = (f64::from(frame.counts[ci][head]) + ALPHA * unit) / (total + ALPHA);
                frame.g[ci][head] = (smoothed / unit).ln();
            }
        }
    }
    found
}

/// How the read weights the heads.
#[derive(Clone, Copy)]
enum Weights<'a> {
    /// The fitted gate.
    Gate(&'a [f64]),
    /// Head 0 alone.
    Bi,
    /// Head 0 at one, the rest at `share`.
    Eq(f64),
    /// One head alone.
    Single(usize),
}

/// The lift of every candidate under `weights`, and the normalizer over the full alphabet.
fn pool(frame: &mut Frame, weights: Weights<'_>, heads: usize) -> f64 {
    let m = frame.cand.len();
    let mut z = 1.0;
    for ci in 0..m {
        let g = &frame.g[ci];
        let lift = match weights {
            Weights::Gate(lambda) => {
                let mut sum = 0.0;
                for head in 0..heads {
                    sum += lambda[head] * g[head];
                }
                sum
            }
            Weights::Bi => g[0],
            Weights::Eq(share) => {
                let mut sum = 0.0;
                for head in 1..heads {
                    sum += g[head];
                }
                g[0] + share * sum
            }
            Weights::Single(head) => g[head],
        };
        frame.lift[ci] = lift;
        z += frame.p0[ci] * (lift.min(EXP_CLAMP).exp() - 1.0);
    }
    z
}

/// The bits of one observed token under the read that `pool` just filled.
fn bits_of(frame: &Frame, unit: f64, z: f64, y_pos: Option<usize>) -> f64 {
    let p = match y_pos {
        Some(ci) => frame.p0[ci] * frame.lift[ci].min(EXP_CLAMP).exp() / z,
        None => unit / z,
    };
    -p.max(f64::MIN_POSITIVE).log2()
}

/// Score the documents in `ranges` against the frozen bank, splitting the ranges across workers.
///
/// Every worker reads the shared tables and keeps its own [`Context`]; the accumulated `Stats` are
/// summed, so the result equals the sequential pass up to floating-point addition order.
#[allow(
    clippy::too_many_arguments,
    reason = "the harness's scoring geometry: the frozen tables, the ranges, the gate, the base \
              fold, the cache slot and the work split are separate state pieces"
)]
fn score_pass(
    bank: &TokenBank,
    tokens: &[u32],
    ranges: &[(usize, usize)],
    lambda: &[f64],
    kn: Option<&TokenKn>,
    cache: Option<usize>,
    matches: &[MatchHead],
    fit: &[u32],
    sample: usize,
    full: bool,
    workers: usize,
) -> Stats {
    let workers = workers.clamp(1, ranges.len().max(1));
    if workers == 1 {
        return score_chunk(
            bank, tokens, ranges, lambda, kn, cache, matches, fit, sample, full, 0,
        );
    }
    let total: u64 = ranges.iter().map(|&(a, b)| (b - a) as u64).sum();
    let target = total.div_ceil(workers as u64);
    let mut bounds = Vec::with_capacity(workers + 1);
    bounds.push(0usize);
    let mut chunk_tokens = 0u64;
    for (index, &(a, b)) in ranges.iter().enumerate() {
        chunk_tokens += (b - a) as u64;
        if chunk_tokens >= target && bounds.len() < workers && index + 1 < ranges.len() {
            bounds.push(index + 1);
            chunk_tokens = 0;
        }
    }
    bounds.push(ranges.len());
    let mut bases = Vec::with_capacity(bounds.len());
    let mut base = 0u64;
    for pair in bounds.windows(2) {
        bases.push(base);
        base += ranges[pair[0]..pair[1]]
            .iter()
            .map(|&(a, b)| (b - a) as u64)
            .sum::<u64>();
    }
    let parts: Vec<Stats> = std::thread::scope(|scope| {
        let handles: Vec<_> = bounds
            .windows(2)
            .zip(&bases)
            .map(|(pair, &base)| {
                let slice = &ranges[pair[0]..pair[1]];
                scope.spawn(move || {
                    score_chunk(
                        bank, tokens, slice, lambda, kn, cache, matches, fit, sample, full, base,
                    )
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().expect("scoring worker"))
            .collect()
    });
    let mut stats = Stats::new();
    for part in parts {
        stats.merge(&part);
    }
    stats
}

/// Score one contiguous slice of ranges; `base` is the number of tokens before it.
#[allow(
    clippy::too_many_arguments,
    reason = "one scoring worker's slice: the same geometry as `score_pass` plus the byte base"
)]
fn score_chunk(
    bank: &TokenBank,
    tokens: &[u32],
    ranges: &[(usize, usize)],
    lambda: &[f64],
    kn: Option<&TokenKn>,
    cache: Option<usize>,
    matches: &[MatchHead],
    fit: &[u32],
    sample: usize,
    full: bool,
    base: u64,
) -> Stats {
    let heads = lambda.len();
    let mut stats = Stats::new();
    let mut ctx = Context::default();
    let mut kn_ctx = KnContext::default();
    let mut doc_cache = DocCache::new(CACHE_WIDTH.load(std::sync::atomic::Ordering::Relaxed));
    let mut hits = Vec::with_capacity(256);
    let mut frame = Frame::new();
    let mut order: Vec<usize> = Vec::with_capacity(256);
    let mut index = base;
    for &(a, b) in ranges {
        let doc = &tokens[a..b];
        ctx.reset_doc(doc_hash(doc));
        kn_ctx.reset();
        doc_cache.reset();
        for (t, &y) in doc.iter().enumerate() {
            let read_base = match kn {
                Some(kn) => Base::Kn(kn, kn.view(&kn_ctx)),
                None => Base::Uni,
            };
            let locus = (!matches.is_empty() && heads > 0).then_some(MatchLocus {
                heads: matches,
                fit,
                doc,
                t,
                slot0: heads - matches.len(),
            });
            let found = fill(
                bank,
                &ctx,
                &mut hits,
                &mut frame,
                heads,
                cache.map(|slot| (&doc_cache, slot)),
                locus,
                read_base,
            );
            let m = frame.cand.len();
            let y_pos = frame.cand.binary_search(&y).ok();
            for hit in &hits {
                if hit.tok == y && (hit.head as usize) < heads {
                    stats.covered_by[hit.head as usize] += 1;
                }
            }
            if let Some(slot) = cache {
                if doc_cache.count(y) > 0 {
                    stats.covered_by[slot] += 1;
                }
            }
            if let Some(locus) = locus {
                for (offset, hit) in found.iter().enumerate() {
                    if hit.is_some_and(|m| m.token == y) {
                        stats.covered_by[locus.slot0 + offset] += 1;
                    }
                }
            }
            let unit = read_base.prob(bank, y);
            stats.tokens += 1;
            stats.cands += m as u64;
            stats.bytes += u64::from(bank.meta().len[y as usize]);
            stats.bits_uni += -unit.log2();

            let z = pool(&mut frame, Weights::Gate(lambda), heads);
            stats.bits_gate += bits_of(&frame, unit, z, y_pos);
            if full {
                let z = pool(&mut frame, Weights::Bi, heads);
                stats.bits_bi += bits_of(&frame, unit, z, y_pos);
                let z = pool(&mut frame, Weights::Eq(1.0 / (heads - 1) as f64), heads);
                stats.bits_eq += bits_of(&frame, unit, z, y_pos);
                if y_pos.is_some() {
                    stats.covered += 1;
                }
                // The recall order is the fitted gate's read, so refill the lifts.
                pool(&mut frame, Weights::Gate(lambda), heads);
                order.clear();
                order.extend(0..m);
                order.sort_by(|&i, &j| {
                    frame.lift[j]
                        .partial_cmp(&frame.lift[i])
                        .unwrap_or(std::cmp::Ordering::Equal)
                });
                if let Some(ci) = y_pos {
                    let rank = order
                        .iter()
                        .position(|&index| index == ci)
                        .unwrap_or(usize::MAX);
                    for (k, needed) in RECALL_AT.iter().enumerate() {
                        if rank < *needed {
                            stats.recall[k] += 1;
                        }
                    }
                }
                if (index + 1).is_multiple_of(sample as u64) {
                    for head in 0..heads {
                        let z = pool(&mut frame, Weights::Single(head), heads);
                        stats.bits_single[head] += bits_of(&frame, unit, z, y_pos);
                    }
                    stats.single_bytes += u64::from(bank.meta().len[y as usize]);
                    if let Some(y_ci) = y_pos {
                        let mut mean = [0.0f64; MAX_HEADS];
                        for row in frame.g.iter().take(m) {
                            for head in 0..heads {
                                mean[head] += row[head];
                            }
                        }
                        for head in 0..heads {
                            mean[head] /= m as f64;
                        }
                        for row in frame.g.iter().take(m) {
                            for head in 0..heads {
                                let dh = row[head] - mean[head];
                                for other in 0..heads {
                                    let dk = row[other] - mean[other];
                                    stats.opinion[head][other] += dh * dk;
                                }
                            }
                        }
                        for head in 0..heads {
                            let dh = frame.g[y_ci][head] - mean[head];
                            for other in 0..heads {
                                let dk = frame.g[y_ci][other] - mean[other];
                                stats.signal[head][other] += dh * dk;
                            }
                        }
                        stats.rank_tokens += 1;
                    }
                }
            }
            ctx.advance(y, bank.meta());
            if let Some(kn) = kn {
                kn_ctx.advance(y, kn.order(), kn.vocab());
            }
            if cache.is_some() {
                doc_cache.push(y);
            }
            index += 1;
        }
    }
    stats
}

/// The sampled tune tokens, cached so the line search does not re-query the bank.
///
/// The gate objective depends on the evidence of every candidate, and the bank's evidence is fixed
/// once the fit finishes. Caching the sample turns each line-search pass from `tokens · heads`
/// random bucket reads into arithmetic over `candidates · heads`, which is the difference between
/// eleven minutes and a few seconds on the 200 MB probe.
struct Tune {
    /// Concatenated `p0` of each candidate.
    p0: Vec<f32>,
    /// Concatenated evidence, `heads` values per candidate.
    g: Vec<f32>,
    /// One record per sampled token.
    spans: Vec<Span>,
    bytes: u64,
}

/// Where one sampled token's candidates start, and what the target was.
struct Span {
    start: u32,
    m: u16,
    /// The target's candidate index, or `-1` when the bank did not return it.
    y: i32,
    /// The target's unigram probability, used when it is not a candidate.
    unit: f64,
}

/// Walk the tune range once and cache every `stride`-th token's candidates and evidence.
#[allow(
    clippy::too_many_arguments,
    reason = "the tune walk's geometry: the frozen tables, the ranges, the gate width, the base \
              fold, the cache slot, the match heads and their stream"
)]
fn sample_tune(
    bank: &TokenBank,
    tokens: &[u32],
    ranges: &[(usize, usize)],
    heads: usize,
    kn: Option<&TokenKn>,
    cache: Option<usize>,
    matches: &[MatchHead],
    fit: &[u32],
    stride: u64,
    workers: usize,
) -> Tune {
    let workers = workers.clamp(1, ranges.len().max(1));
    if workers == 1 {
        return sample_tune_chunk(
            bank, tokens, ranges, heads, kn, cache, matches, fit, stride, 0,
        );
    }
    // The stride is global over the tune stream, so a worker starts at the global index of its
    // first range. The sampled set is then identical to the sequential walk, and the parts are
    // concatenated in stream order, which leaves the gate fit bit-identical.
    let total: u64 = ranges.iter().map(|&(a, b)| (b - a) as u64).sum();
    let target = total.div_ceil(workers as u64);
    let mut bounds = Vec::with_capacity(workers + 1);
    bounds.push(0usize);
    let mut chunk_tokens = 0u64;
    for (index, &(a, b)) in ranges.iter().enumerate() {
        chunk_tokens += (b - a) as u64;
        if chunk_tokens >= target && bounds.len() < workers && index + 1 < ranges.len() {
            bounds.push(index + 1);
            chunk_tokens = 0;
        }
    }
    bounds.push(ranges.len());
    let mut bases = Vec::with_capacity(bounds.len());
    let mut base = 0u64;
    for pair in bounds.windows(2) {
        bases.push(base);
        base += ranges[pair[0]..pair[1]]
            .iter()
            .map(|&(a, b)| (b - a) as u64)
            .sum::<u64>();
    }
    let parts: Vec<Tune> = std::thread::scope(|scope| {
        let handles: Vec<_> = bounds
            .windows(2)
            .zip(&bases)
            .map(|(pair, &base)| {
                let slice = &ranges[pair[0]..pair[1]];
                scope.spawn(move || {
                    sample_tune_chunk(
                        bank, tokens, slice, heads, kn, cache, matches, fit, stride, base,
                    )
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().expect("tune worker"))
            .collect()
    });
    let mut tune = Tune {
        p0: Vec::new(),
        g: Vec::new(),
        spans: Vec::new(),
        bytes: 0,
    };
    for part in parts {
        let offset = tune.p0.len() as u32;
        tune.p0.extend_from_slice(&part.p0);
        tune.g.extend_from_slice(&part.g);
        for mut span in part.spans {
            span.start += offset;
            tune.spans.push(span);
        }
        tune.bytes += part.bytes;
    }
    tune
}

/// One worker's slice of the tune walk; `index_base` is the global index of its first token.
#[allow(
    clippy::too_many_arguments,
    reason = "one worker's slice of the tune walk: the frozen tables, the ranges, the gate width, \
              the base fold, the cache slot, the match heads and the stride offset"
)]
fn sample_tune_chunk(
    bank: &TokenBank,
    tokens: &[u32],
    ranges: &[(usize, usize)],
    heads: usize,
    kn: Option<&TokenKn>,
    cache: Option<usize>,
    matches: &[MatchHead],
    fit: &[u32],
    stride: u64,
    index_base: u64,
) -> Tune {
    let mut tune = Tune {
        p0: Vec::new(),
        g: Vec::new(),
        spans: Vec::new(),
        bytes: 0,
    };
    let mut ctx = Context::default();
    let mut kn_ctx = KnContext::default();
    let mut doc_cache = DocCache::new(CACHE_WIDTH.load(std::sync::atomic::Ordering::Relaxed));
    let mut hits = Vec::with_capacity(256);
    let mut frame = Frame::new();
    let mut index = index_base;
    for &(a, b) in ranges {
        let doc = &tokens[a..b];
        ctx.reset_doc(doc_hash(doc));
        kn_ctx.reset();
        doc_cache.reset();
        for (t, &y) in doc.iter().enumerate() {
            if index.is_multiple_of(stride) {
                let read_base = match kn {
                    Some(kn) => Base::Kn(kn, kn.view(&kn_ctx)),
                    None => Base::Uni,
                };
                let locus = (!matches.is_empty() && heads > 0).then_some(MatchLocus {
                    heads: matches,
                    fit,
                    doc,
                    t,
                    slot0: heads - matches.len(),
                });
                fill(
                    bank,
                    &ctx,
                    &mut hits,
                    &mut frame,
                    heads,
                    cache.map(|slot| (&doc_cache, slot)),
                    locus,
                    read_base,
                );
                let m = frame.cand.len();
                let start = tune.p0.len() as u32;
                tune.p0
                    .extend(frame.p0[..m].iter().map(|&value| value as f32));
                for row in frame.g.iter().take(m) {
                    tune.g
                        .extend(row[..heads].iter().map(|&value| value as f32));
                }
                tune.spans.push(Span {
                    start,
                    m: m as u16,
                    y: frame
                        .cand
                        .binary_search(&y)
                        .map_or(-1, |ci| i32::try_from(ci).unwrap_or(-1)),
                    unit: read_base.prob(bank, y),
                });
                tune.bytes += u64::from(bank.meta().len[y as usize]);
            }
            index += 1;
            ctx.advance(y, bank.meta());
            if let Some(kn) = kn {
                kn_ctx.advance(y, kn.order(), kn.vocab());
            }
            if cache.is_some() {
                doc_cache.push(y);
            }
        }
    }
    tune
}

/// Fit the gate on the cached tune sample by gradient descent with a backtracking line search.
///
/// The objective is the mean negative log-likelihood of the read in nats per sampled token. The
/// gradient of a convex objective and a line search that accepts only a decrease make the fit
/// stable where a diagonal Newton step is not: a head that rarely fires has near-zero curvature
/// and would otherwise take an unbounded step.
fn fit_gate(tune: &Tune, lambda: &mut [f64], workers: usize) -> u64 {
    let heads = lambda.len();
    let mut trial = vec![0.0; heads];
    let (mut nll, mut grad) = nll_grad_cached(tune, lambda, workers);
    let count = tune.spans.len() as u64;
    let bytes = tune.bytes;
    let mut used = count;
    for iteration in 0..FIT_ITERS {
        let mut eta = 1.0;
        let mut accepted = false;
        for _ in 0..16 {
            for head in 0..heads {
                trial[head] =
                    (lambda[head] - eta * grad[head] / count.max(1) as f64).clamp(-10.0, 10.0);
            }
            let (trial_nll, _) = nll_grad_cached(tune, &trial, workers);
            if trial_nll < nll {
                lambda.copy_from_slice(&trial);
                nll = trial_nll;
                accepted = true;
                break;
            }
            eta *= 0.5;
        }
        if !accepted {
            break;
        }
        let bb = nll / std::f64::consts::LN_2 / bytes as f64;
        println!(
            "  iter {}: eta {:.4}, sample {:.4} b/B, lambda {}",
            iteration + 1,
            eta,
            bb,
            lambda
                .iter()
                .map(|weight| format!("{weight:.3}"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        let (next, next_grad) = nll_grad_cached(tune, lambda, workers);
        nll = next;
        grad = next_grad;
        used = count;
        if bytes == 0 {
            break;
        }
    }
    used
}

/// The summed negative log-likelihood and gradient over the cached sample, split across workers.
///
/// Each worker owns a contiguous span of samples and returns its own gradient; the parts are
/// summed. The sample is fixed, so this is the sequential objective up to addition order.
fn nll_grad_cached(tune: &Tune, lambda: &[f64], workers: usize) -> (f64, Vec<f64>) {
    let heads = lambda.len();
    if tune.spans.is_empty() {
        return (0.0, vec![0.0; heads]);
    }
    let workers = workers.clamp(1, tune.spans.len());
    if workers == 1 {
        return nll_grad_chunk(tune, lambda, &tune.spans);
    }
    let target = tune.spans.len().div_ceil(workers);
    let parts: Vec<(f64, Vec<f64>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = tune
            .spans
            .chunks(target)
            .map(|spans| scope.spawn(move || nll_grad_chunk(tune, lambda, spans)))
            .collect();
        handles
            .into_iter()
            .map(|handle| handle.join().expect("gate worker"))
            .collect()
    });
    let mut nll = 0.0;
    let mut grad = vec![0.0; heads];
    for (part_nll, part_grad) in parts {
        nll += part_nll;
        for (total, part) in grad.iter_mut().zip(part_grad) {
            *total += part;
        }
    }
    (nll, grad)
}

/// The negative log-likelihood and gradient over one contiguous run of cached samples.
fn nll_grad_chunk(tune: &Tune, lambda: &[f64], spans: &[Span]) -> (f64, Vec<f64>) {
    let heads = lambda.len();
    let mut grad = vec![0.0; heads];
    let mut lifts = Vec::with_capacity(256);
    let mut nll = 0.0;
    for span in spans {
        let start = span.start as usize;
        let m = span.m as usize;
        lifts.clear();
        let mut z = 1.0;
        for ci in 0..m {
            let base = (start + ci) * heads;
            let mut lift = 0.0;
            for head in 0..heads {
                lift += lambda[head] * f64::from(tune.g[base + head]);
            }
            let lift = lift.min(EXP_CLAMP);
            lifts.push(lift);
            z += f64::from(tune.p0[start + ci]) * (lift.exp() - 1.0);
        }
        let p_y = match span.y {
            y if y >= 0 => {
                let ci = y as usize;
                f64::from(tune.p0[start + ci]) * lifts[ci].exp() / z
            }
            _ => span.unit / z,
        };
        nll += -p_y.max(f64::MIN_POSITIVE).ln();
        for ci in 0..m {
            let p = f64::from(tune.p0[start + ci]) * lifts[ci].exp() / z;
            let base = (start + ci) * heads;
            for head in 0..heads {
                grad[head] += p * f64::from(tune.g[base + head]);
            }
        }
        let y = span.y;
        if y >= 0 {
            let base = (start + y as usize) * heads;
            for head in 0..heads {
                grad[head] -= f64::from(tune.g[base + head]);
            }
        }
    }
    (nll, grad)
}

/// Read a little-endian `u32` file.
fn read_u32s(path: &str) -> Result<Vec<u32>, Box<dyn Error>> {
    let raw = std::fs::read(path)?;
    if raw.len() % 4 != 0 {
        return Err(format!("{path} is not a u32 stream").into());
    }
    let mut out = Vec::with_capacity(raw.len() / 4);
    for chunk in raw.as_chunks::<4>().0 {
        out.push(u32::from_le_bytes(*chunk));
    }
    Ok(out)
}

/// The `(start, end)` ranges of the NUL-delimited documents.
fn doc_ranges(tokens: &[u32]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut start = 0usize;
    for i in 0..=tokens.len() {
        if i == tokens.len() || tokens[i] == u32::MAX {
            if i > start {
                out.push((start, i));
            }
            start = i + 1;
        }
    }
    out
}

/// The Jacobi eigenvalues of a symmetric matrix, descending.
#[allow(
    clippy::many_single_char_names,
    reason = "the rotation indices p, q, the matrix a, its order n and the rotation t, c, s are \
              the standard Jacobi notation"
)]
fn jacobi(mut a: [[f64; MAX_HEADS]; MAX_HEADS], n: usize) -> Vec<f64> {
    for _ in 0..64 {
        let mut off = 0.0;
        for p in 0..n {
            for q in p + 1..n {
                off += a[p][q] * a[p][q];
            }
        }
        if off < 1e-20 {
            break;
        }
        for p in 0..n {
            for q in p + 1..n {
                let apq = a[p][q];
                if apq.abs() < 1e-20 {
                    continue;
                }
                let theta = (a[q][q] - a[p][p]) / (2.0 * apq);
                let t = if theta >= 0.0 {
                    1.0 / (theta + (theta * theta + 1.0).sqrt())
                } else {
                    -1.0 / (-theta + (theta * theta + 1.0).sqrt())
                };
                let c = 1.0 / (t * t + 1.0).sqrt();
                let s = t * c;
                let app = a[p][p];
                let aqq = a[q][q];
                a[p][p] = app - t * apq;
                a[q][q] = aqq + t * apq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
                for r in 0..n {
                    if r != p && r != q {
                        let arp = a[r][p];
                        let arq = a[r][q];
                        a[r][p] = c * arp - s * arq;
                        a[p][r] = a[r][p];
                        a[r][q] = s * arp + c * arq;
                        a[q][r] = a[r][q];
                    }
                }
            }
        }
    }
    let mut values: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    values.sort_by(|x, y| y.partial_cmp(x).unwrap_or(std::cmp::Ordering::Equal));
    values
}

/// Roy–Vetterli effective rank; `energy` squares the eigenvalues.
fn erank(values: &[f64], n: usize, energy: bool) -> f64 {
    let weight = |value: f64| {
        let value = value.max(0.0);
        if energy {
            value * value
        } else {
            value
        }
    };
    let total: f64 = values.iter().take(n).map(|&value| weight(value)).sum();
    if total <= 0.0 {
        return 0.0;
    }
    let mut entropy = 0.0;
    for &value in values.iter().take(n) {
        let p = weight(value) / total;
        if p > 0.0 {
            entropy -= p * p.ln();
        }
    }
    entropy.exp()
}

/// Cumulative eigenvalue energy through the first `k` components.
fn cumulative(values: &[f64], n: usize, k: usize) -> f64 {
    let total: f64 = values.iter().take(n).map(|value| value.max(0.0)).sum();
    if total <= 0.0 {
        return 0.0;
    }
    values
        .iter()
        .take(k.min(n))
        .map(|value| value.max(0.0))
        .sum::<f64>()
        / total
}
