# Working on apeiron

Instructions for contributors and for coding agents. Human contributors also read
[CONTRIBUTING.md](CONTRIBUTING.md).

apeiron is `R[x]/(x² − σ)`, its `Cell<i64>` word kernel, the flat/spill tables, and the proof
stack. The neural, count-memory and machine-learning stack lives in the workspace member `nous`,
which depends on `apeiron`. The Rust is extracted to Lean with Aeneas and Charon; the Lean theorems
link the extracted bodies to the canonical definitions in `proof/canonical/`. The
[book](book/src/introduction.md) is the reader's documentation.

## What this repository is

This repository is the home of `apeiron` and `nous`: the algebra `R[x]/(x² - σ)` and its `Cell<i64>`
word kernel, deterministic flat/spill tables, crypto and policy kernels, and the neural,
count-memory, GGUF inference, quantisation and Vulkan/SPIR-V stack, with the Lean proof bridge
alongside them.

Changes are judged by their own correctness evidence, tests, measurements and stated scope, not
against a fixed model-size or throughput target. A pack, a benchmark row, a demo or a single
measurement is evidence for the artifact it measured and for nothing above it; every claim states
what it does not cover.

`GOAL.md` records historical planning and status. It is reference material, not a mandatory target
for every change.

## One path

The CPU engine has one projection path, not one per quantisation format. `matmat_q8act` is the
entry. It walks the weight rows once, decodes each 32-lane group through a carrier dial, and folds
that group against every activation column in the call. Decode is `k = 1`; prefill is `k > 1`; both
take the same loop. A format is a carrier value, not a kernel.

| dial | values | changes |
|---|---|---|
| carrier | `F16`, `Q8_0`, `Q5_0`, `Q4_K`, `Q6_K`, ternary, packed | block geometry and code unpack |
| columns `k` | `1..4096` | activation columns folded per weight read |
| dot core | AVX2, AVX-VNNI, portable | the 32-lane integer dot |
| accumulator | power-of-two `i64` lanes, checked `i128` | range proof and refusal route |

`ternary` is an exploratory activation dial opened by the agent in W2, not a requested path, and it
is refuted on quality: 77,741,390 PPL against the same-binary q8act control's 72.988013. It is not
a product route, and no claim rests on it.

Adding a bit depth adds a carrier row. It does not add a projection function, a second row loop, a
`gemm_*` or `*_row_*` sibling, or an `if ggml_type == ...` beside an existing kernel. A carrier's
block core may use a different instruction; that is a dot dial on the same loop.

The one exception is the correctness oracle: `matvec_fixed` on the dequantised weights, or the
per-column `matvec_q8act`. It exists to validate the fast path, never as a production route. An
acceptance run keeps it to at most about ten tokens. A verification campaign too slow for the
available machine runs on a larger or rented host (for example vast.ai or a cloud VM), not as a
second path.

Debt, not precedent: the pooled `Q8_0` VNNI entry and the pooled `Q4_K`/`Q6_K` entries still sit
beside the shared loop. They fold into it next. New work does not copy their shape.

## Porting the CPU fast paths from llama.cpp

The CPU baseline is llama.cpp, and the target is parity and then a win on every CPU workload:
prefill at each participant count, decode at each context, and the turn. The mechanism is its source
and the code its compiler emits, read together. A ratio copied from a table is not the mechanism,
and an estimate from the C is a `model` until the emitted code is on disk.

1. **Pin the source.** Keep a local `llama.cpp` clone at the commit the comparison receipt names
   (`049326a` today); `git -C <llama.cpp-clone> log -1` is the provenance line. Read the kernel that owns
   the phase: `ggml/src/ggml-cpu/arch/x86/repack.cpp` (the repacked GEMM,
   `ggml_gemm_q8_0_4x8_q8_0`, `ggml_gemm_q4_K_8x8_q8_K`), `ggml/src/ggml-cpu/arch/x86/quants.c`
   (the vector dots), `ggml/src/ggml-cpu/vec.cpp`, `ggml/src/ggml-cpu/ops.cpp`.
2. **Emit the LLVM and the assembly.** Build that commit with the comparison's flags
   (`-DGGML_NATIVE=ON -DGGML_LTO=OFF`); compile the hot translation unit with
   `clang -O3 -march=native -S -emit-llvm` and disassemble the linked symbol with `objdump -d`.
   Keep both files beside the receipt. The block geometry, register tile, unpack, loop order,
   prefetch and tail are read from that output, not inferred.
3. **Port the loop, not the API.** The repack, the block layout, the row tile and the dot enter the
   one `matmat_q8act` path as a carrier or dot dial: a weight repack at load, a wider row block, a
   different 32-lane core, a different loop order. A second projection function, a `gemm_*` sibling
   or a copy of llama.cpp's call graph is not a port. An `unsafe` core carries its safe twin and
   equality test; an extracted body changes only through the maintainer gate.
4. **Measure paired.** Same host, same model class, same prompt and token counts, both binaries
   interleaved, three runs with the spread. A kernel-rate gain whose wall does not move is a
   kernel-rate step and says so. Parity, then a win, on the named workload is the closure; the
   receipt names the phase share and the `1/(1 − s)` ceiling like any other speed change.

The analysis is part of the change: the receipt carries the source lines, the IR and assembly paths,
the instruction and cycle counts for both sides on the same function, and the loop difference the
port removes.

## Resource discipline

Use the machine you have. Nothing in this repository requires a particular remote host or account.
Run one heavy job at a time on a machine (build, test, fit, benchmark) and leave room for the
desktop and other work. When a local resource guard is available, run heavy jobs through it; on a
shared or memory-constrained host, check free memory and load first, cap jobs and threads for the
machine (for example `cargo -j 1`), set swap to zero where appropriate, and do not run `cargo`,
`bun`, `npm`, `mix`, `make`, `just` or `docker build` in parallel with another heavy job. A command
that spawns an uncapped build is not admitted and its result is not evidence. Do not call a real
binary by absolute path or reset `PATH`.

**Device work.** A Vulkan or CUDA result is evidence for the device and driver it ran on; name the
device, driver and host in the receipt. Before a **timed** device run, make sure the GPU is quiet;
on NVIDIA, `nvidia-smi --query-gpu=utilization.gpu,memory.used --format=csv,noheader` should report
under 10% and under 2048 MiB used, and anything higher means wait, because a kernel under a game or
another job is measured beside it. A correctness run or a CPU build can proceed while the GPU is
busy with other work if memory allows, but a **timed** result taken under load is not evidence. The
target device's own measurement is the one that decides a target claim; a faster machine does not
stand in for it. A device correctness gate (`tools/gpu-correctness-gate.sh`) needs a Vulkan device
and therefore does not run in CI; run it on a host that has one.

A host with the pinned `glslc` (the version and flags are in `tools/provenance.toml`) reproduces
the committed `nous/src/gpu/spirv` images byte-for-byte; a host without that compiler may fail the
byte comparison for toolchain reasons rather than a code defect, and a host without a Vulkan device
can do the byte check but not the device tests. State the host, toolchain and what was skipped in
the receipt. CPU-tier results (`cargo test --workspace --locked`, clippy, fmt,
`tools/check-claims.py`, `tools/book-check.py`, `mdbook build` and `mdbook test`,
`proof/regen.sh --check`) are decided by CPU load and free memory like any other job; a shader, a
Vulkan device test and a GPU fit are the jobs the device decides.

**Disk is often the binding resource.** Build products (`target/`, `_build/`, `node_modules/`,
`deps/`, `dist/`, `proof/.lake/`, `proof/corpus/.lake/`) are never committed and are never shared
between incompatible toolchains. Copy an artifact, not a tree, and keep enough free disk for the
job before starting it.

## Orient

1. `book/src/introduction.md`, then the chapter for the area you change.
2. `proof/README.md`: extraction, the bridge, exact commands, what is not established.
3. The source you will change, read in full. A summary of a file is not the file.
4. `GOAL.md` when you need historical planning or status; it is not an obligatory target.

Where a document disagrees with the source or a gate, the source and the gate win. Fix the
document.

## Initiative

For agents. The task as stated is the authorisation; do not ask for it again.

- Act on a clear request. Do the whole job, in order, without a confirmation between steps.
- Read-only commands (`git fetch`, `git status`, `git log`, `cargo test`, `ls`, `grep`) run without
  asking, in this repository.
- Local, reversible changes inside the task run without asking: fast-forward `git pull --ff-only`,
  add a remote, create a file the task needs. Say what changed in the report.
- A blocker inside the task gets diagnosed and fixed in the same turn: read the failing script or
  log, find the cause, apply the fix. Report the cause and the fix, not the question.
- Scope the work to the target. Skip unrelated clones and large third-party trees; a command
  that runs more than a minute goes to the background while the next step proceeds.
- Independent angles run in parallel, not in one lane. A task with two or three disjoint parts (one
  carrier per agent, one criterion per agent, one receipt per agent) spawns one subagent per part
  in one batch; each gets its own files, its own artifact and its own gate command, and returns
  both. The main lane integrates and runs the shared gate. Serialising independent reads or
  measurements is a defect, not caution.
- Pick the default and state it. Ask only when the answer changes what is built and the code,
  the docs and the request do not decide it.
- Report in the order result, evidence, what remains. No preamble, no restating the request. A
  result that is short of the target says so in that sentence, with the factor: "8.1–12.2 tok/s
  against 24 at 200k, 2.0–3.0× short", not "the ceiling is 26.96".
- Still confirm first, every time: history rewrites (`reset`, forced push, rebase of shared or
  diverged branches), deleting files with work you did not make, and publishing outside the
  repository. A diverged branch is reported with the counts and the options.
- The derivation gate (`.claude/hooks/derivation_gate.py`, `.intent/`, `.claude/settings*.json`)
  is the owner's control. An agent does not edit, stub or route around it; on a gate failure it
  reports the cause and the one-line fix for the owner to run with `!`.

## Dogfood

A harness defect met while doing the work — a tool that hangs, a command that kills its own shell,
a job record that cannot say what it ran — is filed where the agent cannot rewrite it. The only
write under `.intent/` an agent makes is this append-only log; the derivation gate's own files stay
the owner's.

```sh
intent friction add --root <repo-root> --class tool --evidence <path>:<line> \
  --observed '<the exact failure, the command and what it returned>'
intent friction screen <id> --component … --edit … --symptom … --falsifier … --metric … \
  --cost … --guard … --prune …
```

`add` has no bar. `screen` is the bar: it names the missing field instead of accepting a candidate
that cannot be evaluated. A candidate names a mechanism in `intent`, not in this repository; the
receipt carries the ids it filed.

## Gates

Two tiers. A contributor runs the first before proposing a change; CI runs both.

**Contributor gate** (Rust and documentation; minutes, no Lean toolchain):

```sh
cargo test --workspace --all-features --locked
cargo clippy --workspace --all-features --all-targets --locked -- -D warnings
cargo fmt --all -- --check
python3 tools/check-claims.py
python3 tools/book-check.py
mdbook build book && mdbook test book -L target/debug/deps
```

On a memory-constrained host run clippy with `-j 1`; the derived cap can terminate `-j 2`. A
mixed-feature `target/` makes `mdbook test` fail with `E0464` (several `apeiron`/`nous` rlibs);
build once into a clean `CARGO_TARGET_DIR` with
`cargo build --lib --all-features --locked -p apeiron -p nous` and point `-L` at its
`debug/deps`. Neither is a code defect; a receipt says which directory the result came from.

A CPU-only host or CI without the pinned `glslc` can report the GPU suite red for toolchain
reasons: the byte comparisons need the pinned compiler (`tools/provenance.toml`) and the device
tests need a Vulkan device. The `coopmat` byte check also runs with `gpu` off, so a CPU-only run of
`cargo test --workspace --locked` can fail on that check alone. State the host, `glslc` version and
which tests ran or were skipped; a host with the pinned compiler reproduces all committed images
even without a Vulkan device. `mdbook test` needs its own target directory when features are mixed:

```sh
CARGO_TARGET_DIR=$HOME/apeiron-mdbook cargo build --lib --all-features --locked -p apeiron -p nous
mdbook test book -L $HOME/apeiron-mdbook/debug/deps
```

**Device correctness gate** (any change under `nous/src/gpu/` or `nous/src/engine/` that the Vulkan path runs;
needs a Vulkan device, so it does not run in CI):

```sh
tools/gpu-correctness-gate.sh --model <gguf> --tokenizer <tokenizer.json>
```

The device tests that score a kernel against an oracle are `#[ignore]`d so the default suite runs
without a device, and no CI job can run them. They are therefore routed through this one command and
nothing else: a correctness test that no gate invokes is not a correctness test. The gate's exit 1 is
the refusal.

Every Rust file this suite compiles must build on Windows as well as Linux. A contributor or CI host
may be Linux while a device host is Windows, so a POSIX-only call (`getrusage`, `prctl`, `mallopt`,
`mmap`, `sched_getcpu`) or a bare `dlopen` in a test makes every device test unrunnable on Windows
while Linux CI stays green. Put those calls behind `cfg(target_os = "linux")`/`cfg(unix)` and reach
the loader through `gpu::vulkan::{open_library, dlsym_step}`, never a second `extern "C"`
declaration (`bench/gpu/1796341200-host-parity.md`).

The oracle is the CPU exact engine (`KernelMode::Exact`) or a mirrored chart, never a second GPU
path. Two device paths agreeing with each other is not evidence of correctness — they share their
bugs. A verdict that scores a GPU path against another GPU path is refused.

**Compare numerics with tolerances, never with token identity.** Floating-point addition is not
associative, so two correct kernels that sum in different orders return different values. A device
kernel is checked against the CPU oracle with a relative-error bound on the value it produces (the
logit row, the hidden row, the projection), never with `assert_eq!` on the argmax, a token id or
another discrete choice. A token-level gate is valid only on an end-to-end claim where the model's
answer is the thing under test (does it write "Jupiter"), and even there it is a quality check, not
a kernel check.

- `tests/test-backend-ops.cpp` in a local `llama.cpp` clone compares every backend op against the
  CPU with a per-op tolerance (`1e-7`, `1e-6`, `1e-4`, `1e-1`); that is the reference pattern.
- PyTorch states the property outright: "results may not be reproducible between CPU and GPU
  executions, even when using identical seeds", because "floating-point addition is not
  associative" (https://docs.pytorch.org/docs/stable/notes/randomness.html).

A tie (top-2 logit gap within a few tenths) that breaks differently on the device is expected and
is not a defect. A disagreement is investigated when it is larger than reassociation can produce —
the per-op tolerance times the depth — and then by diffing the logit row or a per-layer value, not
by staring at the argmax. Chasing a token mismatch that sits inside the tolerance is a non-issue
and the cost of that chase is a defect in the investigation, not in the kernel.

**Maintainer gate** (a change under `proof/` or to a Rust file the extraction includes; needs the
pinned Aeneas, Charon and Lean, and a Lean build of several GB):

```sh
proof/bootstrap.sh              # build the pinned Aeneas and Charon (once)
proof/regen.sh --check          # fail if the committed extraction differs from the source
cd proof/corpus && lake build   # the bridge, including the axiom audit
```

Run Lean from the package directory, never `lake -d` from elsewhere: the toolchain is chosen by the
package's `lean-toolchain`. Lean builds can take several GB. Run them through a local resource
guard if one is available and use `LEAN_NUM_THREADS=1`. If the build needs more memory or CPU than
the current machine has available, run it on a host configured for it; use CPU load and free memory
to decide, not the GPU. Do not raise a resource cap to force it. `set_option maxHeartbeats 0` and
unbounded kernel reduction are not accepted in a committed proof.

**Performance gate** (any change that claims a speedup): the phase split above on the unmodified
tree, with `--target` set to the phase the change edits. It needs a model and a pack, so it is not
part of the contributor gate; a receipt that claims a speedup without it is refused. The gate is
executable, not documentary: exit 1 is the refusal.

## Evidence grades

Every stated result carries one grade, and the grade names the artifact behind it.

| grade | meaning |
|---|---|
| `proved` | a Lean kernel check passes for a named theorem; for Rust, the extraction is from the real source and a refinement theorem links the body to the canonical definition, with every axiom within `propext`, `Classical.choice`, `Quot.sound` |
| `tested` | a named `cargo test` runs the path and its boundary cases |
| `measured` | a named command ran on a named machine and its output was read |
| `model` or `anchor` | a mapping or a design assumption; true as a mapping, not evidence of correctness |

A citation to a theorem, a paper or another repository is a pointer. It is `proved` only when the
theorem exists and the link in this repository is checked. `python3 tools/check-claims.py` enforces
that a graded claim names an artifact that resolves.

## Ceilings

A speed target or claim is checked against the device ceiling before it is called reachable or
unreachable; the ceiling is computed, not asserted. Decode is bounded twice:

```text
tok/s ≤ min( bandwidth ÷ bytes-per-token , issue-rate ÷ instructions-per-weight )
```

`bytes-per-token` counts every tensor read on every token, the output head included; an embedding
lookup is not read; the KV read is part of it. `issue-rate` is physical cores × clock × IPC, and
`instructions-per-weight` is counted from the kernel or its assembly. A receipt states both bounds,
with the spec peak and the measured bandwidth as separate rows, and names the binding one. A target
is quoted with its margin ("30.4 tok/s of 42.7 GB/s, 98.8% of spec peak"), never with an adjective.
A ceiling computed before the measurement does not become optional because a benchmark looks good.

A gap inside the run's spread is not a verdict; state the spread and the utilization it implies,
never a refusal. A configuration's ceiling is never the model's ceiling - the pack geometry belongs
in the same sentence as the number: the same sign dot spans 19.91 with the `Q6_K` head and 26.96
with the fitted head, and the `Q4_K_M` pack is 6.40 under a different carrier.

Decode is bounded a third time, by the pipeline: a phase that holds share `s` of the token cannot
exceed `1/(1 − s)`, whatever its kernel does. See [The dominant term](#the-dominant-term).

## The dominant term

A token is a pipeline. A speed change can only move the phase that owns the time, so the split is
measured before the target is chosen, not after the number disappoints. The ceiling a target
inherits is `1/(1 − share)`: a phase at 18% cannot exceed 1.22× however fast its kernel becomes.

```sh
cargo run -p nous --release --locked --example phase_split -- \
  --model <gguf> [--pack <nqp>] [--target <phase>]
```

`phase_split` takes `APEIRON_TRACE` over a decode run, prints each leaf phase's ms/token and share
of wall, and names the dominant term (a leaf, the head, or the pass's untraced remainder). With
`--target` it exits 1 unless that term is the largest; the refusal prints both shares and both
ceilings. `untraced` is a legal target and means "instrument the pass first". `pool.wait` is an
overlay: a large value means the work was cut too fine to schedule, not that the kernel is slow.

The measured case: the 0.6B v3 fixture put 82% of a decode token in the tied `F16` head
(`q8act_plan(F16) = Reference`: one scalar dequantization and one checked `i128` dot per weight) and
18% in all 196 NQ projections. Any sign-dot work was capped at 1.22×. Moving the head to a `Q8_0`
`output.weight` put it on the fused block reader and took 3.44 → 21.42 tok/s at width 4
(`bench/cpu/1794813322-q8-head-fixture.md`). The reader, not the arithmetic, owned the token.

A performance receipt quotes the split it measured, the target's share, its `1/share` ceiling, and
the post-change split. A receipt whose target was not the dominant term is refused; the fix is to
change the target, not to explain the ceiling. The same rule applies inside a phase: time the
sub-steps (weight read, decode, dot, activation pack, pool dispatch) before choosing one.

**A split is evidence for the artifact it measured and for nothing above it.** The 0.6B fixture's
head was 82–91% of its token, and the reader change there moved 3.44 → 21.42 tok/s, **6.2×**; the 8B
model's head is 7.7% of its token, so the ceiling on that lever is `1/(1 − 0.077)` = **1.083×**
(`bench/cpu/1795814289-nq8b-pair.md`). A whole-model claim names the model artifact and its own
split; a 0.6B row says `fixture` in its title, its evidence cell and its result sentence, and its
ratio is never carried into a larger-model claim. The fixture pair is a regression test for the
fixture, not evidence for another checkpoint.

## Unsafe

An `unsafe` block is admitted only with a safe twin in the crate: the same input domain, the same
arithmetic and the same bounds, written without `unsafe`. The twin is the extracted body, and a
`proved` theorem over it is the arithmetic claim. The intrinsic body is `tested` equal to the twin
over the boundary lengths, never `proved`: Aeneas does not model `core::arch`, inline assembly or
raw-pointer arithmetic, so nothing that reaches those operations can appear in an extracted body.
A block whose logic has no twin, or whose twin has no equality test, is not admissible; rewrite it
in safe Rust or remove it. Adding a twin to `proof/extract/lib.rs` is part of adding the `unsafe`.

The safe twin is not a second production route. It is the specification the kernel is checked
against, the same way `matvec_q8act` is the oracle for the pooled loop.

The surface that predates this rule is debt, listed in `proof/README.md`; it is not precedent.
`sign_dot_avx2` has its safe twin `sign_dot_i64` and the equality test
`the_vector_source_equals_the_scalar_source`; the `Q4_K` packed lane `q4_k_row_lanes_avx2` has only
the oracle equality `pooled_q4_k_matches_per_column`, so it is `tested` debt: its arithmetic is
still duplicated rather than expressed by a safe twin.

## Compression, quality and performance claims

Each result is checked by an artifact on the same model, head and token stream; do not infer a
model result from a smaller model or a single layer.

- **Compression.** The pack header is the rate. A per-layer allocation states every layer's rate and
  the weighted average; the average is the measured number. The dense sign-factor cap for a linear
  `m × n` at rank `m` is `(m+n)/n` b/w; a plan above the cap names the residual mechanism, and
  `nq_fit` writes no residual today.
- **Quality.** A PPL receipt names the model, the pack, the token count, the context, the head and
  the teacher. A partial pack is labeled partial; a layer control is not a model result; a smaller
  model is a fixture or lower bound, not a result for another checkpoint. **The preconditioner is
  part of the result.** The reference path uses the activation Gram diagonal (`nq_fit --diag-dir`,
  `g{l}.{tag}.{gram}.diag.i64`); the example's column-RMS fallback is not a quality path. A control
  and its treatment use the same preconditioner; changing it is not a tree comparison.
- **Rate.** A speed claim names the artifact, the phase split, the target phase's share, and the
  `1/(1-s)` ceiling. The CPU and GPU paths are separate claims with their own receipts. Report the
  measured rate on the named machine and do not carry a smaller fixture's ratio to another
  checkpoint.

**Fit budget.** A fit campaign multiplies the measured per-linear iteration by the linear count and
by T before it starts. A receipt that quotes a per-layer figure as a model figure is wrong by the
layer count. `tools/fit-budget.py` computes the wall and exits 1 over the cap:

```sh
python3 tools/fit-budget.py --iteration-seconds 9072 --iters 200 --cap-hours 6
# 504.00 h > 6.00 h: refuse (exit 1)
python3 tools/fit-budget.py --iteration-seconds 9072 --iters 2 --cap-hours 6
# 5.04 h <= 6.00 h: admit (exit 0)
```

The cap selects the host or the algorithm, never T. T is the campaign's quality parameter; when the
projected wall exceeds the cap, use a faster host or change the algorithm, not a smaller T to fit
the cap.

**Fit preflight.** Before spending the full wall, fit one layer at the campaign's T on the device
path and score the one-layer pack. A `norm: OutOfRange`, a nonzero exit, an `admm_loss` outside the
reference band, or a CPU-only build stops it. A layer fit at a smaller T is a shape test, not a
preflight. A fit whose forward cannot run is not an upper bound. The campaign runs
`nq_fit --require-device`; the flag exits 1 when the binary was built without `nous`'s `gpu` feature
or no cooperative-matrix device loads.

## Context is two tiers

Long context is bounded hot state plus a cold tier read by selection, not a larger dense cache. The
design is settled and the 1M path is only through the second tier; the port is the open half.

- **Hot.** The dense `KvState` ring holds the most recent positions and is read every token. It is
  bounded by the position budget, not by the context length: a few thousand positions at 4 bit. At
  1,827 positions the 0.6B reads 229,376 B/position of F32 KV and `attn.core` owns 49.8% of the
  token — the replacement targets attention, not the head (`bench/cpu/1795170568-nq06-context-split.md`).
- **Cold.** Sealed block rows live outside the dense plane, one record per `(layer, kv-head, block)`,
  in the canonical flat/spill `Table` (`nous/src/engine/step/cold_store.rs`), and are gathered by block. A
  block the store does not hold is a refusal, never a read of the plane the rows came from. The
  record format exists and is re-exported; it is **not** wired into the step path and has no test
  yet. PLAN S5 is that wiring plus the file tier, S8 repeats it on the 8B. Do not report the long-
  context budget from the component's existence.
- **Selection.** Past the hot ring a token attends to the blocks selection keeps plus the ring. The
  hot path is O(1) or O(log n); a cold gather is O(blocks kept) and the store payload is O(tokens).
  The 512 MB block cache, not a larger ring, is what makes 1M reachable at the byte budget
  (PLAN §1, S5, S8).

Two cold objects exist in the lineage and are not interchangeable. `FinderRecall.ColdStore`
(`AC2-MEM`, 9 B/token) stores token ids and a hash chain and recalls a token by exact recompute; it
holds no KV vectors and cannot serve a row gather. `ColdStore` here holds Q32.32 rows and returns
them bit-for-bit at 8 B/word, so its payload is O(tokens) and is **not** 9 B/token. The long-context
solution already found is the pair: recall/selection chooses positions, the block store reads the
chosen rows. It was built in the `fold`/bedrock line (`ColdDecode`, `ColdTier`, `FinderRecall`,
cited in `cold_store.rs`), which is not in this repository; this repository has the record format and
the plan, not the serving path. Do not re-derive either, and do not quote one at the other's byte
count.

Accounting: a 1 GiB budget at 200k over the 7B geometry is **1.4976 bits/value**, so the cold
carrier is sign or 1.25 bit; a 4-bit cold store is 3.23 GB and is a disk figure. Report resident
(hot ring, index, block cache) and cold payload/disk separately, never summed into a flat claim.
The file-backed plane (`KvState::with_file`) relocates bytes to disk; it is not a reduction of the
200k state. Open: quality at 200k - a sign-only carrier changes every score, and the certificate
proves which blocks contribute exactly zero, not that a sign-only block is exact - plus the
200k/1M NIAH gate (`bench/notes/context-budget.md`).

## Definition of done

- The change names its purpose and the evidence behind it: test, proof or measurement, with the
  scope and what the result does not cover. If it references a criterion in `GOAL.md`, name the
  criterion id and the part left open. A narrower claim says it is narrower.
- The change is on the path the crate builds and runs. No stub, parallel copy or dead code.
- Partial operations state their domain: total, `Option`, `Result`, checked or panicking. No silent
  domain reduction, no infallible signature over an operation that can lose bits.
- A Rust claim in Lean is made over the real source: the extraction includes it by `#[path]` and
  calls the real body. A wrapper may fix a type; it does not restate the formula.
- A mutation of the real source in a throwaway copy turns the proof or test red, and restoring it
  turns it green. A check that cannot fail carries no weight.
- A performance claim gives the command, machine, metric and interval, and is the mean over at least
  three runs with the observed spread. A change inside the spread seen on unchanged code is not a
  change. Rebuild before a timed run (`touch src/lib.rs`) so the binary matches the source.
- A speed change names the traced phase it targets and that phase's share on the unmodified tree;
  `nous/examples/phase_split --target` exits 0 there. A change to a phase that is not the dominant term is
  refused, whatever its local ratio.
- The change states what it does not cover: rustc and LLVM code generation, the kernel ABI, Vulkan
  drivers and the GPU, and the `unsafe` container.
- A function whose cost is not O(1) carries a comment giving its time and space, the unit they are
  counted in and the recurrence or loop that derives them.

## Writing

- State mechanism and evidence. A table does not "want", a map does not "refuse".
- Use the standard name for a mathematical object, with attribution for borrowed ones: norm form
  (Gauss 1801), dual numbers (Clifford 1873), split-complex numbers (Cockle 1848).
- Present tense for what is. No dates in prose; git has them.
- Fewest words that keep every path, hash, identifier and number. Tables and bullets over paragraphs.
- A comment carries a reason the code cannot state. It does not restate the declaration.

## Boundaries

- Do not run `git stash`, `reset`, `checkout`, `restore` or `clean` over a tree with work you did
  not make.
- A change touches the files its task names. If it needs another file, sequence it separately.
- Build products (`target/`, `proof/.lake/`, `proof/corpus/.lake/`) are not tracked and are not
  shared between incompatible toolchains.
- No network listener, server or client in `src/`, `nous/src/`, `examples/` or `nous/examples/`. A change that adds one is
  security-relevant; see `SECURITY.md`.
- Vendored third-party code is limited to benchmark and comparison fixtures.
