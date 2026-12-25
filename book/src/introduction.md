# Introduction

`apeiron` is a Rust crate and a Lean 4 development built around one algebra, `R[x]/(x² − s)`. The
crate implements that algebra (`Cell<R>` and its norm form `a² − sb²`), fast deterministic flat/spill
hash tables (`freq::Table`, `CoordMap`, `FreqMap`), and an exact-integer CPU/Vulkan inference engine
for GGUF models. The Lean development in `proof/` extracts the `Cell<i64>` word bodies through
Charon and Aeneas and refines them against canonical definitions in `proof/canonical/`.

## Why these pieces share one tree

One ring with `s ∈ {-1, 0, 1}` unifies the complex (elliptic), dual (parabolic), and split-complex
(hyperbolic) faces. Passing `Sigma` as a value keeps face-specific rules - such as two independent
channels and lossy discard on the hyperbolic face - inside the type system rather than across
separate implementations.

The tables are the fastest general-purpose map in the crate. `CoordMap` and `FreqMap` beat
`hashbrown` by upwards of 2.2× on its benchmarked map and count workloads, and by more on large
parallel count builds. They are seedless, keyed by the face of the algebra, bounded to
`PROBE_CAP = 16` primary probes with an AVL overflow tree, deterministic across processes and
proved against HashDoS on the extracted `u64`/`i64` table. Speed does not come at the cost of
determinism or bounded worst-case probes.

The CPU inference engine applies the same discipline: `matmat_q8act` is one projection loop over a
carrier dial (`F16`, `Q8_0`, `Q5_0`, `Q4_K`, `Q6_K`, packed and 1-bit sign factors) for both decode
(`k = 1`) and prefill (`k > 1`). Keeping the algebra, tables, quantiser, context method and kernels
in one repository keeps the integer accounting (Q32.32 fixed-point on the token path), overflow
refusal route and verification boundary under one set of gates. The Vulkan path emits SPIR-V
in-tree for broadly compatible DP4A kernels and keeps the same integer arithmetic.

## Evidence

Every claim in this book carries an evidence grade: `proved` (a Lean kernel check), `tested` (a
named Cargo test), `measured` (a named command and host), or `model`/`anchor` (a design mapping).
Nothing below the extraction - `rustc`, LLVM, the kernel ABI, Vulkan drivers, or GPU hardware - is
in the proofs, and the crate's cryptographic modules are unaudited.

## How to read this book

| Part | Reader | Content |
|---|---|---|
| [Getting started](start/install.md) | anyone building Rust | install, `Cell`, `Table`, running a model on CPU and GPU |
| [Theory](theory/algebra.md) | anyone wanting the math | `R[x]/(x² − s)`, the three faces, scalars, addressing, the table |
| [Verification](verification/evidence.md) | anyone auditing claims | evidence grades, extraction, refinement, controls, trust boundary |
| [Engine](engine/onepath.md) | anyone running or tuning inference | one path, GGUF formats, NanoQuant packs, CPU kernels, SPIR-V, benchmark protocol |
| [Reference](reference/glossary.md) | anyone looking up terms | glossary and bibliography |

- To build the crate and run your first example, start at [Install](start/install.md).
- To run a GGUF model or NanoQuant pack, go to [Run a model](start/model.md) and
  [One path](engine/onepath.md).
- To audit what is proved, tested, and open, read [Evidence and grades](verification/evidence.md)
  and [Trust boundary](verification/trust.md).
