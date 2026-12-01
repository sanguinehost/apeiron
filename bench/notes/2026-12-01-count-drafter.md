# The count drafter on the 8B stream: 10–11% per draft, and the order does not carry it

Criterion: **T1** (the drafter half), with C1 as the byte context. Grade: `measured` for the
acceptance, the table size and the greedy walls; `model` for the per-token cost and the speed
ratio. Result: the mode table accepts **10.0–11.4% of drafts** on two held-out 8B streams
(0.796–0.910 accepted per round, 22.4–30.9% first-proposal hit), **below the 0.20 gate**. The
order-4 table is not what carries even that: an order-1 unigram with the same doc fallback scores
11.5% on the same stream, with 245 accepted against 244. Speculation pays only when the per-draft
acceptance exceeds the verified column's cost `c`; the measured `c` is 0.60–0.66 at 2k and 0.57 at
ctx 0 (the lookup arm, `bench/cpu/2026-12-01-nq8b-20tps.md` §5). Break-even needs `a ≥ c ≈ 0.6`, and
no measured arm approaches it: even a hypothetical `a = 0.30` gives `S = 0.54–0.59`, and the count
arm's 0.10–0.11 gives `S ≈ 0.32`.

The ordered-state arm is not entered: the gate is α < 0.20, and the permutation-invariant state is
`TokenKn`'s, not this ordered 4-gram table's.

## 1. What is fitted, and what it is not

The drafter is the **mode of an n-gram count table**, fitted on `wiki.train.raw` tokenized with the
pack's own `tokenizer.json` (2,518,408 ids). For every context of 0–3 preceding ids it keeps one
candidate successor and a Boyer–Moore counter:

```text
on successor x:  candidate == x  -> counter += 1
                 counter == 0    -> candidate = x, counter = 1
                 otherwise       -> counter -= 1
```

A context with a strict majority resolves to its mode exactly; a context split three ways can name
a non-mode. That is the declared approximation, and it is why this table is **not** `TokenKn`:
`TokenKn` holds the full `(context, successor)` counts and is read by `read_at`, but its successor
set cannot be enumerated at order 4 on this vocabulary — `for_each_count` requires the packed
keying, and four 18-bit symbols do not fit a `u64` (`src/token_kn.rs:989`). A drafter needs the argmax,
not the distribution, so the mode table is the drafter-shaped view of the same counts. The key is
FNV-1a over the 4 ids (`examples/count_accept.rs:104`); a collision merges two contexts and can
only mispredict, never change an emitted id. It is fitted on train text only; no part of it is
keyed by the stream it is scored on.

The fallback is the document-local count the `DocCache` holds: an unseen context proposes the most
frequent id of the trailing 512 stream ids, and only when that id was seen at least twice. At
order 1 the table has one entry (the corpus unigram), so `propose` never falls back; at order 4 the
table answers for seen contexts and the window answers otherwise.

## 2. The harness

`examples/count_accept.rs`. It generates 512 greedy ids from a held-out `wiki.test.raw` document,
then replays the drafter over the causal prefix: propose up to 8, accept the longest matching
prefix, emit the verifier's free token after it. That is the acceptance a verified decoder would
see, with no model work repeated. The engine's own `verify_round` is stricter — it accepts a draft
only when **all** proposals match and emits one id otherwise (`src/engine/step/spec.rs:382`) — so
the accepted/round below is an **upper bound** on the engine's emission; the full-accept column is
what the engine would keep.

```sh
APEIRON_THREADS=4 target/release/examples/count_accept \
  --model ~/models/arelath/nq8b/skeleton-q6k-q4kembed.gguf \
  --pack ~/models/arelath/nq8b-v4-s0/model.nqp \
  --tokenizer ~/models/arelath/nq8b/tokenizer.json \
  --train ~/models/wikitext2/wikitext-2-raw/wiki.train.raw \
  --prompt-file <held-out doc> --n 512 --order 4 --draft 8
```

## 3. Acceptance

Two held-out documents, both `wiki.test.raw`, neither in the fit:

| stream | first-proposal hit | α per draft | accepted/round | ids/round | rounds | full accepts (8/8) | greedy ms/token |
|---|---:|---:|---:|---:|---:|---:|---:|
| `count-p1`, order 4 | 22.4% | **11.4%** | 0.910 | 1.910 | 268 | 15 | 253.258 |
| `count-p2`, order 4 | 30.9% | **10.0%** | 0.796 | 1.796 | 285 | 4 | 226.496 |
| `count-p1`, order 1 | 22.8% | 11.5% | 0.918 | 1.918 | 267 | 15 | 227.398 |

The order-4 and order-1 histograms are the same to two rounds
(`[208,21,6,5,2,2,5,4,15]` against `[206,22,6,5,2,2,5,4,15]`): the 51.4 MB table contributes
**nothing** on this stream. The 15 full accepts are the model's runs of one id: the same prompt's
greedy stream opens with four `95523`, then `89892, 32800, 198` (`lookup-ctx0.log` prints the first
64), and the long runs recur. They are not a context the fitted 4-grams resolve. The accepted/round
is the run structure and the 512-id window, not the count stack.

The same table on held-out **text** is worse, not better, so the model stream is its best case:

| text stream (held out) | order | first hit | α per draft | accepted/round | rounds |
|---|---:|---:|---:|---:|---:|
| `wiki.test.raw` head, 512 ids | 4 | 19.4% | 3.4% | 0.270 | 403 |
| lines 400–520 | 4 | 11.3% | 1.6% | 0.130 | 453 |
| lines 900–1020 | 4 | 10.8% | 1.7% | 0.133 | 452 |
| lines 400–520 | 1 | 5.6% | 0.7% | 0.056 | 485 |

On text the order doubles the first-proposal hit (11.3% against 5.6%) but the per-draft rate stays
1.6–3.4%. The five streams span 1.6–11.4% per draft; none reaches 20%.

### Why the gate stops it

A round verifies `1 + d` columns for `1 + a·d` emitted ids, at `c` tokens per verified column:
`S = (1 + a·d) / (1 + c·d)`. `S > 1` needs `a > c`.

The measured `c` is the exact per-column path's, because the tiled path that makes a column cheap is
**not bit-identical** to the per-column read on this pack (`bench/cpu/2026-12-01-nq8b-20tps.md` §5).
At ctx 0 with `APEIRON_ATTN_TILE=0`, `generate_lookup` spends 43.612 s decoding 64 ids plus 20.114 s
of prefill (measured with `--n 1`), 63 rounds, 240 drafts, 0 accepted: `692.3 ms` per round at
`3.81` drafts, against `217.149 ms` greedy. That is `c = (692.3/217.149 − 1)/3.81 = 0.574`.

With `a = 0.10–0.11` the best draft is `S = 1.8 / (1 + 0.574·8) ≈ 0.32`; at `d = 1` it is
`1.11 / 1.574 ≈ 0.71`. There is no draft length that pays at ctx 0. At 2k over 512 ids the same exact path measures
`c = 0.60–0.66` at `a = 0.261`, so `S = 3.09/5.8–6.3 = 0.49–0.53` and the engine's all-or-nothing
policy gives `0.34×` measured (three runs). The tiled path is `c = 0.62` at its
measured draft count and its acceptance is not trustworthy (its ids differ from greedy), so it does
not change the verdict for the count arm: `a = 0.10–0.11 < c` at both contexts.

The engine's own policy is all-or-nothing (`verify_round`, `src/engine/step/spec.rs:382`): a partial
match emits one id and discards the matched prefix. The exact engine therefore emits 1.0 ids/round
here, below even the `1 + a·d` the model assumes. A longest-prefix accept is a `spec.rs` change (the
maintainer gate) and would recover the partial matches, but with `a < c` it cannot reach `S > 1`.

The **ordered-state arm** is not entered. `CountState`'s `(suffix, bag)` state is
permutation-invariant (`score_eq_of_perm`), but this drafter's context is an exact ordered 4-gram
and its first proposal already conditions on the last 3 ids; the failure is chaining after the
first proposal, not permutation. The order-1 control measures the same stream with no 4-gram
context at all and does not fall (11.5% against 11.4%), which is the empirical form of the same
statement. Adding an order-carrying `TokenKn` state would be a new model family and a
`token_kn.rs` change (the maintainer gate), not a drafter knob.

## 4. The 200k accounting

The table is set by the corpus, not by context length: **2,220,191 mode entries**, 8 B key + 8 B
value at the `HashMap` load factor, **51.4 MB by the capacity bound** (printed at fit; it is an
upper bound on the live entries, not an allocator count). Per emitted token the read is one hash of
the last 4 ids per draft step (≤8 probes per round) plus the window scan, bounded at 512 ids, so
`measured` 51.4 MB resident and `model` ≤2 KB of window per token; the table is the same object at
8k and at 200k. The verifier is what grows with context: the 8B KV is 294,912 B/position F32, 59 GB
at 200k, and 14.7 GB on the i8 carrier — both above this 6.7 GiB host, so **the 200k row is
computed, not run**; C1's cold tier is the mechanism that would make it runnable and it is not wired
here (the task keeps the cold store out).

## 5. Anti-hardcoding

No token, prompt, expected output or acceptance count is hardcoded. The table is fitted on
`wiki.train.raw` (2,518,408 ids) and scored on four held-out `wiki.test.raw` slices and two 8B
streams generated from them; the key is the causal context, never the file or the position. The doc
fallback reads only the trailing 512 emitted ids. The order-1 control is the same harness with a
one-entry table, and it reports 11.5% against 11.4%, so the measured acceptance is not a table keyed
to the benchmark.

## 6. What this does not cover

`TokenKn`'s own bits/byte on this corpus (measured on the ClimbMix and WritingPrompts arms, not
here); the ordered-state arm (not entered, above); a learned drafter head (training is forbidden);
any 200k run (the C1 tier is separate); and the exactness of the engine's speculative path, which
fails independently of this drafter — see `bench/cpu/2026-12-01-nq8b-20tps.md` §5.
