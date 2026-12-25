# apeiron

`apeiron` is a Rust workspace for the algebra `R[x]/(x² − s)` (`Cell<R>` and its norm form
`a² − sb²`), deterministic flat/spill hash tables (`freq::Table`, `CoordMap`, `FreqMap`), and an
exact-integer CPU/Vulkan inference engine for GGUF models (`nous`). `Cell<i64>` word arithmetic is
extracted to Lean 4 and checked against canonical ring definitions in `proof/`. `apeiron`'s default
`full` build has zero crate dependencies; `nous` adds `libc` on Linux for thread affinity and
mapping. Rust 1.89 or later. Apache-2.0.

```rust
use apeiron::{Cell, Sigma};

let z = Cell::<i64>::of(3, 2);
assert_eq!(z.norm_form(Sigma::Elliptic), 13);   // a² + b²  (s = -1)
assert_eq!(z.norm_form(Sigma::Parabolic), 9);   // a²       (s =  0)
assert_eq!(z.norm_form(Sigma::Hyperbolic), 5);  // a² − b²  (s = +1)
```

## Why apeiron

- **A fast, deterministic map.** `apeiron::freq` beats `hashbrown` by upwards of 2.2× on its
  benchmarked map and count workloads, and by much more on large parallel count builds. It is
  seedless, keyed by the face of the algebra rather than a random hash, bounded to
  `PROBE_CAP = 16` primary probes with an AVL overflow tree, and proved against HashDoS on the
  extracted `u64`/`i64` table. Determinism and bounded probes are part of the design, not a tax on
  speed.
- **One projection path.** The CPU engine has one projection loop, not one per quantisation format.
  `matmat_q8act` walks weight rows once, decodes each 32-lane group through a carrier dial (`F16`,
  `Q8_0`, `Q5_0`, `Q4_K`, `Q6_K`, packed and 1-bit sign factors), and folds that group against every
  activation column (`k = 1` decode, `k > 1` prefill). A format is a carrier value, not a new kernel.
  The token path is Q32.32 fixed-point integer arithmetic with checked `i128` accumulation and an
  explicit overflow refusal.
- **Exact and inspectable.** Every `unsafe` SIMD core has a safe twin and an equality test; the
  extracted bodies link to Lean definitions; and the GPU path emits SPIR-V in-tree for broadly
  compatible DP4A Vulkan kernels. The proof stops at the extracted Rust bodies and says so.

The workspace has two main crates. `apeiron` owns the algebra, hash tables, crypto, policy kernels
and proof stack. `nous` depends on `apeiron` and owns the count/LM layer, GGUF and NanoQuant
formats, the Q32.32 inference engine, the quantiser and training path, and the Vulkan/SPIR-V stack.
It is not a general tensor library or training framework.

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
| `experiments` | `algebra` plus `carrier`, `exchange`, `policy` | none |
| `derive` | the `Coord`/`Packed` derives | `syn`, `quote`, `proc-macro2` (build) |

`nous` depends on `apeiron` with `hash`. Its `full` default is `count` plus `engine`; `gpu` is off
by default:

| feature | modules | dependencies |
|---|---|---|
| `count` | count folds, streams, token bank, caches and session reads | `apeiron` (`hash`) |
| `engine` | `format` (GGUF, quant unpacking, BPE), `engine`, `learn`, `numeric`, the SPIR-V builders | `apeiron`, `libc` on Linux |
| `gpu` | `engine` plus the Vulkan runtime, loaded at run time | `apeiron` |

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

For coordinate keys, `CoordMap` regenerates the key from its address and stores no key array;
for folded keys, `FreqMap::count_par` builds large counts in parallel.

```rust
use apeiron::freq::CoordMap;

let mut grid = CoordMap::<u64, i64>::coordinate_with_capacity(0);
grid.insert_with(1_000_003, 5, |old, new| old + new);
grid.insert_with(1_000_003, 5, |old, new| old + new);
assert_eq!(grid.get(&1_000_003), Some(&10));
assert_eq!(grid.get(&1_000_004), None);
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
cargo run -p nous --release --locked --example generate -- \
  --model <model.gguf> --tokenizer <tokenizer.json> --chat --prompt "What is 17 times 23?"
cargo run -p nous --release --locked --example ppl -- \
  --model <model.gguf> --tokenizer <tokenizer.json> --data <wiki.test.raw> --tokens 2048 --ctx 512
cargo run -p nous --release --locked --example phase_split -- --model <model.gguf> --pack <model.nqp>
cd nous/serve && cargo build --release && ./target/release/nq-serve \
  --model <skeleton.gguf> --pack <model.nqp> --tokenizer <tokenizer.json> --bind 127.0.0.1:8080
```

GGUF models, `.nqp` packs, `tokenizer.json`, and evaluation text (`wiki.test.raw`) are not in the
repository.

## Evidence

Every claim carries one grade: `proved` (a Lean kernel check), `tested` (a named Cargo test),
`measured` (a named command run on a named host) or `model`/`anchor` (a design mapping). The proof
covers the extracted Rust bodies, not `rustc`, LLVM, the kernel ABI, Vulkan drivers or the GPU.

| statement | grade | artifact |
|---|---|---|
| `Cell<i64>` multiply and norm form refine canonical ring operations | proved | `word_mul_denote`, `word_norm_denote` in `proof/corpus/WordRefinement.lean` |
| Lean axiom cone stays within `propext`, `Classical.choice`, `Quot.sound` | proved | `proof/corpus/AxiomAudit.lean` |
| SPIR-V fragment header check | proved | `Spirv.checkFragment_header` |
| HashDoS cap on the `u64`/`i64` table: capped probe, overflow AVL height | proved | `extracted_probe_limit_le_cap`, `blocked_all_steps_pass`, `vacant_stop_below_cap`, `avl_height_le`, `capped_build_cost_le` in `proof/corpus/Security/HashDosCapped.lean` |
| executed `freq::Table` (`Stored<u64>`, `Regen<u64>`) refines `Apeiron.Table` on constructors, last-write insert, build fold and read path | proved | `new_mapRep`, `build_refines`, `insert_refines`, `executed_get_refines_canonical_get_total` in `proof/corpus/Map/` |
| cell, table, engine, GPU and SPIR-V boundaries | tested | `cargo test --workspace --all-features --locked` |

The table's measured speed against `hashbrown`, determinism across processes, face-keyed
addressing and bounded probes are the reasons to reach for `freq` first. Its
`fold/hashtrinity` lineage, `Table` safety contract and open proof obligations are detailed in
[the table chapter](book/src/theory/table.md) and `proof/README.md`.

## What this does not claim

- **Cryptography is unaudited.** `aes`, `chacha`, `sha256` and `crypto` pass known-answer vectors
  only and are not side-channel resistant (`aes` indexes its S-box by secret bytes). Do not use
  them to protect real data.
- **`unsafe` is mostly unproved.** Only the `src/map/table` window model sits under a proof; SIMD
  and Vulkan FFI bodies sit outside the Lean extraction.
- **The GPU path is single-tenant.** Vulkan buffers run without `robustBufferAccess`, workgroup
  memory is not cleared between dispatches, and Vulkan reads GGUF payloads, not `.nqp` packs.
- **Nothing below the extraction is in the evidence.** `rustc` and LLVM code generation, the kernel
  ABI, Vulkan drivers and GPU hardware are outside every proof.
- **`i64` is not the real trichotomy.** `Z/2^64` carries the structural half of the algebra, not the
  real classification.

## Documentation and licence

Read the [book](book/src/introduction.md) for installation, algebra, tables, verification and
engine internals. See [AGENTS.md](AGENTS.md), [CONTRIBUTING.md](CONTRIBUTING.md),
[proof/README.md](proof/README.md) and [SECURITY.md](SECURITY.md) for gates, proofs and
vulnerability reporting. Licence: Apache-2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)).
