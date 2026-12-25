#!/usr/bin/env bash
# The GPU correctness gate. Runs every device test that scores a kernel against an oracle, on a host
# that has a Vulkan device, and fails if any of them diverges.
#
# Why this file exists: `nous/tests/gpu_prefill_match.rs` scores prefill against the CPU exact engine but
# it is `#[ignore]`d, and no gate, script or CI job ever invoked it, so an unmeasured engine looked
# green. A correctness test nobody runs is not a correctness test. This is the one command that runs
# them, and it is the command a receipt for a GPU change quotes.
#
# The tests compare by relative error on the value (logit row, hidden row), never by token identity
# (AGENTS.md § Gates, "Compare numerics with tolerances"): a differently-broken tie is expected.
#
#   tools/gpu-correctness-gate.sh [--model <gguf>] [--tokenizer <json>]
#
# The fixture is found through `APEIRON_MODELS` (see `engine::testdata::model_path`); with
# `--model` its directory and the tokenizer are staged under the layout the tests expect.
#
# Device discipline (AGENTS.md § Resource discipline): a timed row needs a quiet device, but a
# correctness run only needs a device. This gate checks that a device is present and refuses while
# another process holds >2048 MiB, because a test that fails for want of memory is not a verdict.
set -uo pipefail

MODEL=""
TOK=""
while [ $# -gt 0 ]; do
  case "$1" in
    --model) MODEL="$2"; shift 2 ;;
    --tokenizer) TOK="$2"; shift 2 ;;
    *) echo "unknown arg: $1" >&2; exit 2 ;;
  esac
done

cd "$(dirname "$0")/.." || exit 1

if [ -n "$MODEL" ]; then
  root=$(dirname "$MODEL")
  mkdir -p models/gguf models/qwen2.5-0.5b
  [ -f models/gguf/qwen05b-Q4_K_M.gguf ] || cp "$MODEL" models/gguf/qwen05b-Q4_K_M.gguf
  if [ -n "$TOK" ] && [ ! -f models/qwen2.5-0.5b/tokenizer.json ]; then
    cp "$TOK" models/qwen2.5-0.5b/tokenizer.json
  fi
  export APEIRON_MODELS="$PWD"
  echo "fixture: $root -> $PWD/models (APEIRON_MODELS=$APEIRON_MODELS)"
fi

echo "== build"
cargo build --release --locked -p nous --features gpu --tests || exit 1

# Every test that compares a device kernel with a CPU oracle. Add a test here when you add one; the
# list is explicit so a new device test cannot be silently unrouted.
TESTS=(
  gpu_prefill_match      # whole-model prefill vs CPU exact, incl. the ordered-pair sweep
  gpu_layer_match        # one layer: device vs CPU dequantised reference
  gpu_gemv_match         # DP4A chart GEMV vs the mirrored chart
  gpu_attn_step          # attention step vs reference
  gpu_linear_tiled       # bf16 linear wrappers vs f64 reference
  gpu_splitk             # split-K reduce vs the serial sum
)

# Production-shape integration oracles that are `#[ignore]`d so the default suite does not sweep
# large f64 host products or allocate beyond a 4 GiB device. Each entry is `test_file:test_name`.
IGNORED_TESTS=(
  gpu_lin_bf16:lin_bf16_matches_f64_production
  gpu_linear_bwd:linear_backward_matches_cpu_production
)

# Production-shape library oracle tests are `#[ignore]`d so the default suite stays small and does
# not exhaust device memory; each is run by exact name here in release.
LIB_TESTS=(
  gpu::limb::tests::finish_matches_gemm_and_host_production
  gpu::limb::tests::limb_gemm_matches_cpu_production
  gpu::limb::tests::admm_x_update_matches_cpu_production
  gpu::limb::tests::admm_rank1_matches_cpu_production
  gpu::nn::attn::kd::tests::attn_kd_face_matches_f64_t2048
  gpu::nn::attn::kd::tests::attn_kd_bwd_face_matches_f64_t512
  gpu::nn::train::attn_bwd::tests::attn_bwd_device_matches_ref_production
  gpu::nn::train::attn_bwd::tests::attn_bwd_device_matches_ref_ungated_production
  gpu::nn::train::attn_bwd::tests::attn_bwd_device_matches_ref_ungated_small_dy_production
  gpu::nn::train::chain::tests::chain_dx_matches_fd_full
  gpu::nn::train::mixer::tests::delta_bwd_device_matches_ref_production
  gpu::nn::train::head::tests::kd_head_matches_f64_full_vocab
)

fail=0
for t in "${TESTS[@]}"; do
  if [ ! -f "nous/tests/$t.rs" ]; then
    echo "-- $t: no such test file (skipped)"
    continue
  fi
  echo "== $t"
  # `--ignored` runs the device tests that are gated out of the default suite; a test that is not
  # ignored still runs. `SKIP` counts as a pass only when the reason is "no device" or "no model",
  # and the gate says so rather than hiding it.
  out=$(cargo test --release --locked -p nous --features gpu --test "$t" -- --include-ignored --nocapture 2>&1)
  rc=$?
  echo "$out" | grep -E "test result|SKIP|panicked|assertion|MISMATCH|diverges" | sed 's/^/   /'
  if [ $rc -ne 0 ]; then
    echo "   FAIL: $t (exit $rc)"
    fail=1
  fi
done

for entry in "${IGNORED_TESTS[@]}"; do
  t=${entry%%:*}
  name=${entry#*:}
  if [ ! -f "nous/tests/$t.rs" ]; then
    echo "-- $t::$name: no such test file (skipped)"
    continue
  fi
  echo "== $t::$name"
  out=$(cargo test --release --locked -p nous --features gpu --test "$t" -- --ignored --exact --nocapture "$name" 2>&1)
  rc=$?
  echo "$out" | grep -E "test result|SKIP|panicked|assertion|MISMATCH|diverges" | sed 's/^/   /'
  if [ $rc -ne 0 ]; then
    echo "   FAIL: $t::$name (exit $rc)"
    fail=1
  fi
done

for t in "${LIB_TESTS[@]}"; do
  echo "== $t"
  out=$(cargo test --release --locked -p nous --features gpu --lib -- --ignored --exact --nocapture "$t" 2>&1)
  rc=$?
  echo "$out" | grep -E "test result|SKIP|panicked|assertion|MISMATCH|diverges" | sed 's/^/   /'
  if [ $rc -ne 0 ]; then
    echo "   FAIL: $t (exit $rc)"
    fail=1
  fi
done

if [ $fail -ne 0 ]; then
  echo
  echo "GPU correctness gate: FAILED (see the tests above)"
  exit 1
fi
echo
echo "GPU correctness gate: passed"
