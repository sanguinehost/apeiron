# The Q2 refit: what the campaign needs, and what is missing

The 1.00 b/w point is refuted for the current upstream factor set and its rank-64 trims, and the
rank allocation was the last lever inside that 1-bit sign-factor family
(`bench/cpu/1796027574-nq8b-trim-alloc.md`). Every lever on that set is measured and closed:

| lever | result | receipt |
|---|---|---|
| uniform rank-64 trim, 0.996410 b/w | 14.171265 PPL, 1.8719× Q4; 0-shot 0.6802× | `1796019241-nq8b-share.md`, `1796026439-nq8b-head-skeleton.md`, `1796027574-nq8b-trim-alloc.md` |
| same bytes, spare the late block | 13.996580 PPL, 1.8489×; 0-shot 0.6937× | `1796027574-nq8b-trim-alloc.md` |
| same bytes, spare the early block | 13.917270 PPL, 1.8384×; 0-shot 0.6959× | same |
| untrimmed 1.018855 b/w control | 12.247327 PPL, 1.6178×; 0-shot 0.7320× | same, `q2-ctrl.out` |
| component order (cut the smallest) | 3.8 % less diagonal energy than the suffix cut; a proxy, not a PPL bound | same, `rank-energy-64.out` |
| residual planes at 1.178785 b/w | 0-shot 0.7534×, refuted | `1794937300-nq8b-q2-rented-host.md` |

The bars are 1.5× Q4 PPL (7.570416) and 0.90× Q4 0-shot (0.740000, the same-binary replay). The
best measured 1.00 point is 1.8384× and 0.6959×. The ratio gap to 0.90 is 0.220; the
early-vs-uniform allocation moves it by 0.0158 (0.0117 mean accuracy; paired flips 18–11, exact
p 0.265) and the late-vs-uniform one by 0.0135 (0.0100; 12–6, p 0.238). A refit is the only path
the receipts leave open; this note pins it.

The 15.7 % truncation cost is not the refit's cost. The upstream factors are fitted at 1.018855 b/w
and the 1.00 packs truncate them; the campaign's dump allocates rank at `APEIRON_NQ_PPM=1000000`
(and the standalone driver at `nq_fit --bits-ppm`), so the refit does not fit above the cap and
cut. The 0-shot is the bar that decides it.

## The pipeline

`tools/nq_campaign.sh` orders the reference stages, each an ignored test:

```
stats  calib_diag_write, calib_onorm_write   tests/learn_calib.rs
dump   nq_dump_write                          tests/learn_calib.rs
block  block_loop                             tests/learn_block_tune.rs
kd     kd_fit                                 tests/learn_kd.rs
ppl    examples/ppl.rs
```

The block loop and KD need a Vulkan device with cooperative matrices; `nq_fit --require-device`
exits 1 without one. The two statistics are the reference preconditioners: the mean input Gram
diagonal `g{l}.{tag}.{gram}.diag.i64` and the mean squared output gradient
`g{l}.{tag}.{kind}.o_norm.i64`. The in-tree `calib_diag_write` / `calib_onorm_write` compute them
with two whole-model CPU backwards per sample; at 128×2048×8B that is **~28 h on the CPU**
(`bench/gpu/campaign/stats.sh:7-9`), so on an 8 vCPU host it is not a campaign stage. The
statistics come from NanoQuant's own `collect_stats(strategy='online')` on the L4
(`bench/gpu/campaign/import_stats.py`), written into the same two cache files; the base's id table
is checked against `get_calib_loader` and rewritten when the draws differ, so the statistics and
`calib_ids.i32` describe the same samples. The two draws do differ: the first stats run prints
`tape matches drawn loader: False` and rewrites the base's dense id table
(`bench/notes/q2-refit-logs/l4-stages.log`). The receipt names the preconditioner's provenance
(imported, not computed by the in-tree pass).

## Prerequisites

| item | state | how it is produced |
|---|---|---|
| teacher `Qwen3-8B-Base` | **present** `823eedf4…` | the checkpoint is pinned by the skeleton's `general.base_model.0.repo_url`; the official `Qwen/Qwen3-8B-Base` safetensors (5 shards, ungated) convert to BF16 GGUF with `~/llama.cpp/convert_hf_to_gguf.py --outtype bf16` at `049326a`; 16,388,043,552 B, converted on the L4 from the 16 GB snapshot (`bench/notes/q2-refit-logs/l4-convert2.out`) |
| calibration base `calib.s128.kld` | **present** `8b1a1674…`, 39,721,601,556 B (`bench/notes/q2-refit-logs/calib.s128.sha256`) | 128 samples × 2048 tokens from wikitext2 **train**, in `_logits_` format: 8-byte magic, `n_ctx`, `n_vocab`, `n_chunk` u32, then `n_ctx·n_chunk` u32 token ids. `KldBase::open` reads only the header and token block; the per-chunk row blocks are never read by the calibration consumers (`src/learn/fold/stats/kldbase.rs`, `tests/learn_calib.rs::base_tokens`) |
| tokenizer | present `9ac67dd6…` (score) and `c0382117…` (base) | `~/models/qwen3-8b/tokenizer.json` on the box scores the packs; `~/models/qwen3-8b-base/tokenizer.json` on the L4 draws the calibration samples (`bench/notes/q2-refit-logs/l4-stages.log`) |
| skeleton | present `4a1978ce…` | `~/models/qwen3-8b/skeleton-q6k-q4kembed.gguf`, the same-precision score skeleton |
| calibration walls | present | `~/models/wiki.test.raw` is the score stream; the calibration stream must be wikitext2 **train**, not this file |
| GPU host | **created** | GCP `infrastructure-499103`; `GPUS_ALL_REGIONS` was **0** and blocked every zone — requested through the Cloud Quotas API (trace `fed28ed8-61d3-423d-be25-b46477dc102a`), approved to 1. On-demand L4 was `STOCKOUT` in seven zones; spot `nq-fit-l4` (g2-standard-8, 8 vCPU, 31 GB, 96 GB disk, `us-central1-a`) runs driver 580.178.04. vast.ai is at −$4.33 and OVH's MCP API returns 401, so GCP is the only funded host |
| Vulkan | **verified on the L4** | `VK_KHR_cooperative_matrix` revision 2 on the NVIDIA device, apiVersion 1.4.312. The driver's ICD initializes **only with an X display**: `libGLX_nvidia` returns `VK_ERROR_INITIALIZATION_FAILED` from `vk_icdNegotiateLoaderICDInterfaceVersion` headless. `Xvfb :99` runs as a systemd unit; commands run with `DISPLAY=:99` |
| 36-layer block range | **fixed** | `tools/nq_campaign.sh` hardcoded `APEIRON_NQ_BLOCKS=0..28` (half-open, blocks 0–27); it now takes `--blocks`, and the 8B runs `--blocks 0..36` |
| wall gate | needs the host | `tools/fit-budget.py --iteration-seconds <host> --iters 400 --cap-hours 24`; the only anchor for the GPU step is `down` at 2.4 s per 100 iterations (AGENTS.md), so 252 linears × 400 iterations is about 40 min of ADMM if the anchor holds — measure it, do not carry it |

## Order

1. Convert and hash the teacher; build `calib.s128.kld`; verify the token block against the
   tokenizer on one sample.
2. Build `--features gpu` on the L4 and confirm `limb device: present` under `DISPLAY=:99`.
3. Import the reference statistics (`import_stats.py`) and run the dump at `APEIRON_NQ_PPM=1000000`.
4. **Preflight**: fit block 0 with `--blocks 0..1` at the campaign's T and score 8 tokens on the
   one-layer pack. Stop on `norm: OutOfRange`, a nonzero exit, an `admm_loss` outside the 0.22–0.35
   band, or a CPU-only build.
5. Measure the per-iteration wall on the host, run `fit-budget.py`, then run the block loop
   `0..36` (half-open: blocks 0–35) and the KD stage.
6. Judge on the six-task 100-item screen and the ctx-2048 PPL, both against the named Q4_K_M file
   (`d98cdcbd…`, 7.570416, 0.740000).

The campaign is not launched: the teacher GGUF (`823eedf4…`) and the base tape are built, the L4
Vulkan device is present, and the preflight has not run. Each is a step, not a refusal. The cost is
an L4 in `us-central1-a` for the measured wall; the receipts name the host when the numbers exist.
