# Results

This page gives the commands that produce throughput numbers and the protocol they follow. It
carries no table of ratios: a number from a document is a hypothesis until the command is re-run.
Run the command on the model, machine and thread count you care about and quote its output.

## Protocol

- A number is a measurement when a named command ran and its output was read.
- Report the mean over at least three runs with the observed spread. A single run is a sample.
- A change inside the spread seen on unchanged code is not a change.
- Name the machine, the metric and the interval. Report before and after.
- Interleave the arms (apeiron and the comparator) round by round, so drift in host load hits both.
- Gate on a quiet host. `engine_profile` measures busy cores before each round and rejects a round
  above `--max-busy`.
- Rebuild before a timed run so the binary matches the source being quoted.

## CPU: prefill and decode against llama.cpp

```sh
cargo run -p nous --release --locked --example engine_profile -- \
  --model <model.gguf> --ids <prompt.ids> \
  --pp 200 --tg 64 --reps 5 \
  --llama <path/to/llama-bench> --llama-threads 8,16,24,32 \
  --max-busy 0.05 --label <name> --out <dir>
```

`pp` is prompt tokens per second and `tg` is generated tokens per second. The comparator runs at
each thread count in `--llama-threads` and the best is used. Each run writes a receipt with the
model digest, the source digest, the machine, the compiler version, the comparator revision and the
per-round ratios. A prompt id file for a 0.8B model is in `nous/tests/fixtures/`.

## GPU decode

```sh
cargo run -p nous --release --locked --features gpu --example gpu_decode_bench -- <model.gguf> --gen 128 --reps 5 --carrier q4
cargo run -p nous --release --locked --features gpu --example gpu_decode_bench -- <model.gguf> --prefill 512 --reps 5 --carrier q4
```

`gpu_decode_bench` reports `tg` and `pp` from device timing and cross-checks the device argmax
against a host scan of the logit row.

## Hash tables

The table benchmark harnesses were removed with the old receipt tree; the table source and its
measured speed history remain in git. To compare the current `freq` table with `hashbrown`, build
an interleaved harness on the same keys and population and report the ratio per workload, with
losses as plainly as wins. The table's design claims and proofs are independent of that harness.

## Correctness before speed

A throughput number is accepted only with agreement against the comparator on the same model: the
first generated tokens match and perplexity matches. The [evidence](../verification/evidence.md)
chapter lists the grade each claim carries. Speed is `measured`, never `proved`.
