# apeiron

`apeiron` is a Rust library for the algebra `R[x]/(x² − σ)` (`Cell<R>` and its norm form
`a² − σb²`), a deterministic flat/spill hash table (`freq::Table`, `CoordMap`, `FreqMap`), and a
CPU/GPU inference engine for GGUF models. `Cell<i64>` word arithmetic is extracted to Lean 4 and
checked against canonical ring definitions in `proof/`. A `hashtrinity`-only build has zero crate
dependencies; the default `full` build adds `libc` on Linux for the engine. Rust 1.89 or later.
Apache-2.0.

```rust
use apeiron::{Cell, Sigma};

let z = Cell::<i64>::of(3, 2);
assert_eq!(z.norm_form(Sigma::Elliptic), 13);   // a² + b²  (σ = -1)
assert_eq!(z.norm_form(Sigma::Parabolic), 9);   // a²       (σ =  0)
assert_eq!(z.norm_form(Sigma::Hyperbolic), 5);  // a² - b²  (σ = +1)
```

The count-memory layer — a generative count model for chat and prose, with a milestone plan — is
[ARCHITECTURE.md](ARCHITECTURE.md).

## Why one algebra and one path

One ring `R[x]/(x² − σ)` with `σ ∈ {−1, 0, 1}` covers the complex (elliptic), dual (parabolic), and
split-complex (hyperbolic) faces. Every operation takes `Sigma` as a value, so face-specific
capabilities — two independent channels and lossy discard on the hyperbolic face — are enforced by
the type instead of duplicated across modules.

The CPU engine applies the same structure: `matmat_q8act` is the single projection path. It walks
weight rows once, decodes each 32-lane group through a carrier dial (`F16`, `Q8_0`, `Q5_0`, `Q4_K`,
`Q6_K`, ternary, or 1-bit sign factors), and folds that group against all activation columns (`k = 1`
decode, `k > 1` prefill). A weight format is a carrier value, not a new kernel. (`ternary` is an
exploratory dial refuted on quality in [1794834226-ternary-ppl](bench/cpu/1794834226-ternary-ppl.md);
it is not a product route.)

This gives one loop to optimise, one set of bounds to prove, one overflow refusal route, and exact
integer accounting (Q32.32 fixed-point on the token path).

| what this buys | what it costs |
|---|---|
| one row loop, thread split, and checked `i128` refusal path across formats | narrow model coverage (`qwen2`, `qwen3`/`qwen35` GGUF architectures) |
| deterministic fixed-point arithmetic and bounded table probes | scaling overhead on unfitted formats; `Q8_0` VNNI debt still beside the loop |
| every `unsafe` SIMD core carries a safe twin and equality test | slower kernel iteration; extracted bodies need the Lean maintainer gate |

## Why apeiron (and why not)

| | apeiron | Burn / Candle | llama.cpp |
|---|---|---|---|
| scope | narrow vertical stack: algebra, tables, one GGUF path, quantiser, context method | general tensor and ML frameworks (training and inference) | broad LLM inference runtime across many architectures and backends |
| arithmetic | Q32.32 integer path; `Cell<i64>` word bodies refined in Lean 4 | floating-point and quantised tensors; no formal refinement | C/C++ floating-point and quantised kernels; no formal refinement |
| maturity | research crate; not yet a llama.cpp replacement | established Rust ML ecosystems | production baseline for local GGUF inference |

The repository holds two crates. `apeiron` is the algebra, hash tables, crypto, policy kernels and
proof stack. `nous` depends on `apeiron` and owns the count/LM layer, GGUF and NanoQuant formats,
the Q32.32 inference engine, the quantiser/training path and the Vulkan/SPIR-V GPU stack. The same
tree keeps the arithmetic bounds end to end. It is not a training framework, not a general tensor
library, and not yet a llama.cpp replacement.

## Use

Clone and build the workspace (`gpu` enables the runtime-loaded Vulkan backend; `derive` enables
`Coord`/`Packed`):

```sh
git clone https://github.com/sanguinehost/apeiron
cd apeiron
cargo build --lib --workspace
```

`apeiron`'s default `full` feature is every core module. A consumer that needs one component turns
the default off and names it, so a hashing-only build fetches no crates at all:

```toml
[dependencies]
apeiron = { path = "../apeiron", default-features = false, features = ["hashtrinity"] }
```

| feature | modules | dependencies |
|---|---|---|
| `algebra` | `scalar`, `cell` | none |
| `hashtrinity` | `algebra` plus the hashtrinity `freq` face (`Table`, `CoordMap`, `FreqMap`) | none |
| `table` | `algebra` plus the flat/spill `table`, `coord`, `fold`, `keystore`, `merge`, `pepper`, `map::count` | none |
| `hash` | `hashtrinity` and `table` | none |
| `crypto` | `crypto` | none |
| `experiments` | `algebra` plus `attn_cut`, `carrier`, `exchange`, `kepler`, `policy` | none |
| `derive` | the `Coord`/`Packed` derives | `syn`, `quote`, `proc-macro2` (build) |

`nous` depends on `apeiron` with `hash`. Its `full` default is `count` plus `engine`; `gpu` is off
by default:

| feature | modules | dependencies |
|---|---|---|
| `count` | count folds, streams, token bank, caches and session reads | `apeiron` (`hash`) |
| `engine` | `format` (GGUF, quant unpacking, BPE), `engine`, `learn`, `numeric`, the SPIR-V builders | `apeiron`, `libc` on Linux |
| `gpu` | `engine` plus the Vulkan runtime | `apeiron` |

Multiply cells on a chosen face, or aggregate keys in the deterministic flat/spill table:

```rust
use apeiron::{Cell, Sigma};
use apeiron::freq::Table;

let p = Cell::<i64>::of(3, 2).mul(Sigma::Hyperbolic, Cell::<i64>::of(1, 5));
assert_eq!((p.a, p.b), (13, 17));

let mut counts = Table::<u64, i64>::new();
for word in [7u64, 9, 7, 7, 9, 4] {
    counts.insert_with(word, 1, |old, new| old + new);
}
assert_eq!(counts.get(&7), Some(&3));
assert_eq!(counts.len(), 3);
```

Build and test the book:

```sh
cargo build --lib --locked -p apeiron -p nous
mdbook build book && mdbook test book -L target/debug/deps
```

Run a model on the CPU (add `--pack <model.nqp>` for a NanoQuant pack; `nous/serve/` is a sibling
workspace that builds `nq-serve`, an OpenAI-compatible HTTP endpoint, keeping the library and
examples socket-free):

```sh
python3 tools/nq_convert.py --source <model-nq.gguf> --out-dir <out-dir>
cargo run -p nous --release --locked --example generate -- \
  --model <model.gguf> --tokenizer <tokenizer.json> --chat --prompt "What is 17 times 23?"
cargo run -p nous --release --locked --example ppl -- \
  --model <model.gguf> --tokenizer <tokenizer.json> --data <wiki.test.raw> --tokens 2048 --ctx 512
cargo run -p nous --release --locked --example prefix_solve -- \
  --model <model.gguf> --tokenizer <tokenizer.json> --pack <model.nqp> --len 1827 --differ 205 --decode 16
cargo run -p nous --release --locked --example phase_split -- --model <model.gguf> --pack <model.nqp>
cd nous/serve && cargo build --release && ./target/release/nq-serve \
  --model <skeleton.gguf> --pack <model.nqp> --tokenizer <tokenizer.json> --bind 127.0.0.1:8080
```

GGUF models, `.nqp` packs, `tokenizer.json`, and evaluation text (`wiki.test.raw`) are not in the
repository. Receipts in `bench/cpu/` and `bench/gpu/` name every file by SHA-256; only
`nous/tests/fixtures/qwen35-prompt2.ids` is tracked in-tree.

## Status

The goal in [GOAL.md](GOAL.md) is a 7B-class model on a 6.6 GiB laptop at about 20 tok/s CPU decode
with a 200,000-token context and at least 2 GiB free memory. **That goal is open.**

**GPU head-to-head (RTX 4090, `apeiron` Vulkan `GpuDecode` vs `llama.cpp` `049326a` CUDA & Vulkan)**
(ratio is `apeiron` over `llama.cpp`; see [2026-12-02-vast-gpu-vs-llamacpp](bench/gpu/2026-12-02-vast-gpu-vs-llamacpp.md)):

| workload | checkpoint | apeiron Vulkan | llama CUDA | llama Vulkan | ratio (vs CUDA / vs VK) | receipt |
|---|---|---:|---:|---:|---:|---|
| `tg128` (`DEC_PDL=3`, 5 rounds) | Qwen2.5-0.5B Q4_K_M | 840.72 tok/s (925.68 warm) | 828.81 tok/s | 781.70 tok/s | **1.014×** / **1.076×** (warm 1.12× / 1.18×) | [2026-12-02-vast-gpu-vs-llamacpp](bench/gpu/2026-12-02-vast-gpu-vs-llamacpp.md) |
| `pp512` (`DEC_PDL=3`) | Qwen2.5-0.5B Q4_K_M | fails cross-check (`EXIT=1`) | 56,409.32 tok/s | 49,696.58 tok/s | — | [2026-12-02-vast-gpu-vs-llamacpp](bench/gpu/2026-12-02-vast-gpu-vs-llamacpp.md) |
| `tg128` (`DEC_PDL=0`, 3 rounds) | Qwen2.5-7B Q4_K_M | 140.34 tok/s (`DEC_PDL=3` panics: 65k spin cap) | 179.85 tok/s | 172.84 tok/s | 0.780× / 0.812× | [2026-12-02-vast-gpu-vs-llamacpp](bench/gpu/2026-12-02-vast-gpu-vs-llamacpp.md) |
| `pp512` (`DEC_PDL=0`, standalone) | Qwen2.5-7B Q4_K_M | **10,412.9 tok/s** (cross-check pass) | 12,189.16 tok/s | 7,119.42 tok/s | 0.854× / **1.463×** | [2026-12-02-vast-gpu-vs-llamacpp](bench/gpu/2026-12-02-vast-gpu-vs-llamacpp.md) |

**Dense GGUF CPU parity** (`i9-14900KF` AVX-VNNI vs `llama.cpp` `60bc8866b`, Q4_K_M recorded from a dirty tree without first-token agreement; plus local non-VNNI laptop `i5-10210U` vs `llama.cpp` `049326a`; ratio is `apeiron` over `llama.cpp`):

| metric | host / ISA | checkpoint | apeiron | llama.cpp | ratio | receipt |
|---|---|---|---:|---:|---:|---|
| pp512 | i9-14900KF (AVX-VNNI) | Qwen3.5-0.8B Q8_0 | 917.82 tok/s | 416.41 tok/s | 2.24× (2.14–2.25) | [1792648053](bench/cpu/1792648053-qwen08b-q8-cpu.md) |
| tg128 | i9-14900KF (AVX-VNNI) | Qwen3.5-0.8B Q8_0 | 92.13 tok/s | 51.42 tok/s | 1.80× (1.70–1.81) | [1792648053](bench/cpu/1792648053-qwen08b-q8-cpu.md) |
| pp512 | i9-14900KF (AVX-VNNI) | Qwen3.5-0.8B Q4_K_M | 658.10 tok/s | 632.67 tok/s | 1.02× (1.00–1.10) | [1792653496](bench/cpu/1792653496-qwen08b-q4km-kqc-live.md) |
| tg128 | i9-14900KF (AVX-VNNI) | Qwen3.5-0.8B Q4_K_M | 84.19 tok/s | 60.39 tok/s | 1.39× (1.33–1.40) | [1792653496](bench/cpu/1792653496-qwen08b-q4km-kqc-live.md) |
| pp513 | i5-10210U (AVX2, 4T, `F32` KV) | Qwen3-0.6B Q8_0 | 23.88 tok/s (unthrottled 5-round mean) | 110.28 tok/s | 0.217× (`875` vs `920 MiB` RSS) | [2026-12-02-laptop-head-to-head](bench/cpu/2026-12-02-laptop-head-to-head.md) |
| tg128 | i5-10210U (AVX2, 4T, `F32` KV) | Qwen3-0.6B Q8_0 | 16.40 tok/s (cool `phase_split` 22.60) | 21.80 tok/s | 0.753× (`875` vs `920 MiB` RSS) | [2026-12-02-laptop-head-to-head](bench/cpu/2026-12-02-laptop-head-to-head.md) |

**NanoQuant packs:**

- **8B decode & prefill vs `llama.cpp` `049326a` `Q4_K_M` (OVH 8-vCPU EPYC-Milan, AVX2, `prompt-2k`, 6 paired rounds):** the 1.00 b/w pack decodes at **22.32 tok/s** mean (21.92–22.48) vs **17.33 tok/s** (**1.288× faster decode**) and prefills at **56.84** vs **49.42 tok/s** (**1.150× faster prefill**; held-out code decode **21.95 tok/s**; [2026-12-02-tmac-prologue-22tps](bench/cpu/2026-12-02-tmac-prologue-22tps.md)).
- **8B on the 15 W laptop (`i5-10210U`, 4T, `Q6_K` head):** **11.27 tok/s** at `prefix=128` (cool) and **8.17 tok/s** at `prefix=1800` (thermally soaked, 2.06–2.26 GiB RSS, **2.45× short** of 20 tok/s T1; [2026-12-02-tmac-prologue-22tps](bench/cpu/2026-12-02-tmac-prologue-22tps.md)).
- **0.6B cold prefill (1,827 tokens):** behind llama.cpp (`049326a`, F16) by **2.07×** at width 4
  (127.66 vs 264.11 tok/s) and **2.59×** at width 8 (177.28 vs 458.87 tok/s) on an 8-vCPU EPYC box
  ([1795573862](bench/cpu/1795573862-prefill-block-and-group.md)); earlier per-column laptop runs
  were 3.69–4.25× behind ([1795490586](bench/cpu/1795490586-nq06-vs-llamacpp.md)).
- **0.6B decode:** **21.42 tok/s** (20.40–22.43) at width 4 on the i5-10210U laptop with a `Q8_0`
  head ([1794813322](bench/cpu/1794813322-q8-head-fixture.md)).
- **8B quality:** v2 (1.124 b/w on replaced linears) is **1.756×** same-checkpoint Q4_K_M at ctx
  128 (28.31 vs 16.12; [1794653685](bench/cpu/1794653685-nq8b-residual-ppl.md)) and **1.607×** at
  ctx 2048 (`Q8_0` head vs stock `Q6_K`, laptop decode 2.25 tok/s;
  [1794879503](bench/cpu/1794879503-nq8b-1124-ctx2048.md)). Adding two sign-residual layers (v3)
  reaches **1.011×** Q4_K_M at ctx 128 (16.30 vs 16.12) at **3.13 b/w** on replaced linears and
  **80.5%** of Q4_K_M's bytes (4.05 GB vs 5.03 GB; [1794653685](bench/cpu/1794653685-nq8b-residual-ppl.md)).
- **Laptop 7B/200k target (≤1.00 b/w, ≤1.5× Q4_K_M PPL, ≥20 tok/s on 15 W laptop):** not met. No 7B laptop T1 closure claim is made.

**Proved, tested, measured, and open:**

| statement | grade | gate |
|---|---|---|
| `Cell<i64>` multiply and norm form refine canonical ring operations | proved | `word_mul_denote`, `word_norm_denote` in `proof/corpus/WordRefinement.lean` |
| Lean axiom cone stays within `propext`, `Classical.choice`, `Quot.sound` | proved | `proof/corpus/AxiomAudit.lean`, checked by `lake build` |
| SPIR-V fragment header check | proved | `Spirv.checkFragment_header` |
| the HashDoS cap on the `u64`/`i64` table: the extracted probe limit is at most `PROBE_CAP = 16`, a successful probe reaches only `.Blocked`/`.Vacant` outcomes below it, and an AVL overflow of `n` entries has height at most `2·log2(n+1)+1` | proved | `extracted_probe_limit_le_cap`, `blocked_all_steps_pass`, `vacant_stop_below_cap`, `avl_height_le`, `capped_build_cost_le` in `proof/corpus/Security/HashDosCapped.lean`; `#audit` in `proof/corpus/AxiomAudit/Core.lean`; the examination count is the model `exams` (`exams_le_cap`), and the key-stream AVL induction is open |
| `Cell`, tables, engine, and SPIR-V checker boundaries | tested | `cargo test --workspace --all-features --locked` |
| CPU throughput against llama.cpp | measured | `cargo run -p nous --release --locked --example engine_profile`, receipts in `bench/cpu/` |
| GPU throughput against llama.cpp (RTX 4090) | measured | `cargo test -p nous --release --locked --features gpu --test gpu_gemv_match`, receipts in `bench/gpu/` |
| executed `freq::Table` (`Stored<u64>`, `Regen<u64>`) refines `Apeiron.Table` on the constructors, last-write insert, `execBuild` fold and reachable read path | proved | `new_mapRep`, `with_capacity_mapRep`, `coordinate_with_capacity_mapRep`, `build_refines`, `coord_build_refines`, `insert_refines`, `coord_insert_refines`, `executed_get_refines_canonical_get_total`, `coord_executed_get_refines_canonical_get_total` in `proof/corpus/Map/`; the insert and build refinements are partial correctness (`= ok s`), and generic `<K, V>`, `FreqMap`, the arbitrary-merge insert and `Table::remove` are not extracted |
| full SPIR-V checker; 7B/200k laptop goal | open | |

## What this does not claim

- **Cryptography is unaudited.** `aes`, `chacha`, `sha256`, and `crypto` pass known-answer vectors
  only and are not side-channel resistant (`aes` indexes its S-box by secret bytes). Do not use
  them to protect real data.
- **`unsafe` is mostly unproved.** Only the `src/map/table` window model sits under a proof; SIMD
  and Vulkan FFI bodies sit outside the Lean extraction.
- **The GPU path is single-tenant.** Vulkan buffers run without `robustBufferAccess`, workgroup
  memory is not cleared between dispatches, and Vulkan reads GGUF payloads, not `.nqp` packs.
- **Nothing below the extraction is in the evidence.** `rustc` and LLVM code generation, the kernel
  ABI, Vulkan drivers, and GPU hardware are outside every proof.
- **`i64` is not the real trichotomy.** `Z/2⁶⁴` carries the structural half of the algebra, not the
  real classification ([scalars](book/src/theory/scalars.md)). Table callbacks must be total and
  must not allocate, panic, or diverge.

## Documentation and licence

Read the [book](book/src/introduction.md) for installation, algebra, tables, verification, and
engine internals. See [GOAL.md](GOAL.md), [AGENTS.md](AGENTS.md), [CONTRIBUTING.md](CONTRIBUTING.md),
[proof/README.md](proof/README.md), and [SECURITY.md](SECURITY.md) for criteria, gates, proofs,
and vulnerability reporting. Licence: Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)).
