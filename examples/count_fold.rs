//! The order-`k` count fold on a byte corpus: fit, score frozen and streaming, and sample.
//!
//! ```sh
//! cargo run --release --example count_fold -- \
//!   --file ~/data/climbmix/train.bin --val ~/data/climbmix/val.bin --order 5
//! ```
//!
//! The score skips the first `order - 1` bytes after every NUL document boundary, so every scored
//! position has a full context. The streaming arm reads, then folds the scored byte; the frozen arm
//! reads, then only advances its context.

#![allow(
    clippy::cast_precision_loss,
    reason = "the walls and bits are diagnostics over counts far below 2^53; the read is f64"
)]

use apeiron::count_fold::CountFold;
use std::error::Error;
use std::fs::File;
use std::io::{BufReader, Read};
use std::time::Instant;

const CHUNK: usize = 4 << 20;

struct Args {
    file: String,
    val: String,
    order: usize,
    train_bytes: u64,
    score_bytes: u64,
    sample: usize,
    temperature: f64,
    prompt: String,
}

fn parse_args() -> Result<Args, Box<dyn Error>> {
    let mut args = Args {
        file: String::new(),
        val: String::new(),
        order: 5,
        train_bytes: 0,
        score_bytes: 0,
        sample: 512,
        temperature: 0.8,
        prompt: "The ".into(),
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--file" => args.file = value()?,
            "--val" => args.val = value()?,
            "--order" => args.order = value()?.parse()?,
            "--train-bytes" => args.train_bytes = value()?.parse()?,
            "--score-bytes" => args.score_bytes = value()?.parse()?,
            "--sample" => args.sample = value()?.parse()?,
            "--temperature" => args.temperature = value()?.parse()?,
            "--prompt" => args.prompt = value()?,
            other => return Err(format!("unknown argument {other:?}").into()),
        }
    }
    if args.file.is_empty() || args.val.is_empty() {
        return Err("--file and --val are required".into());
    }
    Ok(args)
}

/// Fold `bytes` into the model, resetting at each NUL. Returns the bytes read.
fn fit(model: &mut CountFold, path: &str, limit: u64) -> Result<u64, Box<dyn Error>> {
    let mut reader = BufReader::with_capacity(CHUNK, File::open(path)?);
    let mut buffer = vec![0u8; CHUNK];
    let mut bytes = 0u64;
    'outer: loop {
        let read = reader.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        for &byte in &buffer[..read] {
            if byte == 0 {
                model.reset();
            } else {
                model.push(byte).expect("symbol is in the byte alphabet");
            }
            bytes += 1;
            if limit > 0 && bytes >= limit {
                break 'outer;
            }
        }
    }
    Ok(bytes)
}

struct Score {
    bits: f64,
    scored: u64,
    wall: f64,
}

/// Score `path` before folding each byte (`update`) or without folding it (`frozen`).
fn score(
    model: &mut CountFold,
    path: &str,
    limit: u64,
    update: bool,
) -> Result<Score, Box<dyn Error>> {
    model.reset();
    let mut reader = BufReader::with_capacity(CHUNK, File::open(path)?);
    let mut buffer = vec![0u8; CHUNK];
    let mut bits = 0.0f64;
    let mut scored = 0u64;
    let mut read_bytes = 0u64;
    let full = model.order() - 1;
    let start = Instant::now();
    'outer: loop {
        let read = reader.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        for &byte in &buffer[..read] {
            if byte == 0 {
                model.reset();
            } else {
                if model.context_len() == full {
                    let probability = model.read(byte).expect("symbol is in the alphabet");
                    bits -= probability.log2();
                    scored += 1;
                }
                if update {
                    model.push(byte).expect("symbol is in the alphabet");
                } else {
                    model.advance(byte).expect("symbol is in the alphabet");
                }
            }
            read_bytes += 1;
            if limit > 0 && read_bytes >= limit {
                break 'outer;
            }
        }
    }
    Ok(Score {
        bits,
        scored,
        wall: start.elapsed().as_secs_f64(),
    })
}

/// xorshift64*; the example only needs a reproducible stream, not a cryptographic one.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> f64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        let bits = x.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 40;
        (bits as f64) / f64::from(1u32 << 24)
    }
}

fn peak_rss() -> String {
    std::fs::read_to_string("/proc/self/status")
        .unwrap_or_default()
        .lines()
        .find(|line| line.starts_with("VmHWM:"))
        .unwrap_or("VmHWM: ?")
        .trim()
        .to_owned()
}

fn main() -> Result<(), Box<dyn Error>> {
    let args = parse_args()?;
    let mut model = CountFold::new(args.order, 256).ok_or("order must be 1..=8")?;

    let fit_start = Instant::now();
    let fitted = fit(&mut model, &args.file, args.train_bytes)?;
    let fit_wall = fit_start.elapsed().as_secs_f64();
    model.derive_discounts();
    let discounts: Vec<f64> = (1..args.order)
        .map(|depth| model.discount(depth).expect("depth is in range"))
        .collect();

    println!(
        "fit {fitted} B in {fit_wall:.2} s ({:.2} MB/s), order {}",
        fitted as f64 / fit_wall / 1.0e6,
        args.order
    );
    println!("entries per level {:?}", model.table_len());
    println!(
        "discounts {:?}",
        discounts
            .iter()
            .map(|d| format!("{d:.4}"))
            .collect::<Vec<_>>()
    );

    // The sample is drawn after the fit and before the val pass, so it is the fitted model's
    // distribution, not one that has already folded the held-out bytes.
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    model.reset();
    for byte in args.prompt.bytes() {
        model.push(byte).expect("prompt is in the alphabet");
    }
    let mut out = Vec::with_capacity(args.sample);
    for _ in 0..args.sample {
        let unit = rng.next();
        let Some(byte) = model.sample_with(unit, args.temperature) else {
            break;
        };
        if byte == 0 {
            break;
        }
        out.push(byte);
        model.push(byte).expect("sample is in the alphabet");
    }
    println!(
        "sample (T {:.2}, prompt {:?}):",
        args.temperature, args.prompt
    );
    println!("{}", String::from_utf8_lossy(&out));

    let frozen = score(&mut model, &args.val, args.score_bytes, false)?;
    let frozen_bpb = frozen.bits / frozen.scored as f64;
    println!(
        "frozen: {:.4} bits/B over {} positions, {:.2} MB/s ({:.0} ns/B)",
        frozen_bpb,
        frozen.scored,
        frozen.scored as f64 / frozen.wall / 1.0e6,
        frozen.wall * 1.0e9 / frozen.scored as f64
    );

    let streaming = score(&mut model, &args.val, args.score_bytes, true)?;
    let streaming_bpb = streaming.bits / streaming.scored as f64;
    println!(
        "streaming: {:.4} bits/B over {} positions, {:.2} MB/s ({:.0} ns/B)",
        streaming_bpb,
        streaming.scored,
        streaming.scored as f64 / streaming.wall / 1.0e6,
        streaming.wall * 1.0e9 / streaming.scored as f64
    );

    println!("peak {}", peak_rss());
    Ok(())
}
