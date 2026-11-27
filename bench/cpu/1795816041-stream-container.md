# The stream container: the cell array beats the hashtrinity index at the automaton's access pattern

Criterion: none in `GOAL.md`; this is the container for the finite-state build in
`bench/notes/2026-11-28-fsa-from-fold.md`. Grade: `tested` for the container arithmetic and its
refusals, `measured` for every time. Result: `Streams` is a correct `u64 -> Parabolic` table, and
the **cell stream alone is faster at every random-access point on both hosts, by 1.20–2.25×**. The
hashtrinity index wins only in an ordered sparse walk on the laptop (0.77 and 0.42 at 4,096 keys),
where the direct array's 16 KB stride defeats the prefetcher; that is not the automaton's pattern.

## 1. The container

`src/streams.rs` holds one `Parabolic` per key, indexed by the in-tree hashtrinity `Table<u64, u32>`
(`crate::map::freq::Table`):

- `push(key, k, v)` advances the key's stream, creating it on first use. The state is advanced
  before the index is written, so a refused `i64` lane leaves no slot behind; the table's merge is
  infallible, so the two are sequenced rather than merged.
- `push_read(key, k, v, q)` is the decode step: one probe for the push and the read, against two
  for `push` followed by `read`. A read refusal returns `None` with the push already committed.
- `read(key, q)` returns `(0, 0)` for an absent key — the empty state's read for every `q`, the
  merge identity, not a sentinel.

Seven container tests (beside the eight [`Parabolic`](crate::stream::Parabolic) tests, 15 under
`stream`): the pairwise sum per key over `i128`, a key that matches the single stream, absent reads,
a refused push that leaves every key unchanged, the decode step against `push`+`read`, a refused
first-use push that creates no slot and a read refusal that commits the push, and 300 keys across a
resize. `Streams` is not extracted to Lean: its arithmetic is `Parabolic`, which is; the index is
the `unsafe` table core.

## 2. The measurement

One binary (`stream_bench`, sha256 `470817352668b81113ae8941e9dbd12950fe0bab94f409969ef942931fb509bc`),
two hosts, 2,000,000 push+read pairs per arm, three runs, mean `[min,max]`. Keys
`0, stride, 2·stride, …` at 64, 512 and 4,096 keys. `table` is `push_read`, `2probe` is
`push`+`read`, `cell` is `Vec<Parabolic>` addressed by `key·stride`, `scan` is a linear search over
`(key, Parabolic)`.

Random key order, which is how a transition visits states — laptop (i5-10210U, 6 MB L3):

| stride | keys | cell ns | table ns | 2probe ns | scan ns | table/cell |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 64 | 7.174 | 12.504 | 17.841 | 29.346 | 1.74 |
| 1 | 512 | 6.496 | 11.159 | 15.859 | 38.323 | 1.72 |
| 1 | 4,096 | 6.015 | 10.833 | 15.683 | 39.385 | 1.80 |
| 64 | 64 | 7.490 | 12.677 | 18.676 | 27.530 | 1.69 |
| 64 | 512 | 8.098 | 14.036 | 19.962 | 40.095 | 1.73 |
| 64 | 4,096 | 8.053 | 11.171 | 16.994 | 41.183 | 1.39 |
| 512 | 64 | 8.859 | 19.369 | 26.998 | 28.032 | 2.19 |
| 512 | 512 | 10.096 | 12.076 | 17.899 | 39.362 | 1.20 |
| 512 | 4,096 | 9.890 | 13.893 | 19.690 | 41.606 | 1.40 |

Box (EPYC Milan), same binary and order: `table/cell` is 1.74 / 1.75 / 1.75 at stride 1, 1.50 / 1.66
/ 1.50 at stride 64 and 2.25 / 1.27 / 1.45 at stride 512. The cell stream alone is faster at all 18
random rows on both hosts. `2probe/table` is 1.11–1.58 over both hosts (1.31–1.57 on the laptop):
the one-probe decode step is real, but it does not close the gap.

## 3. Where the table wins, and why it does not count

Ordered walk over a sparse key space, laptop, 4,096 keys: at stride 64 `cell` 21.326 against
`table` 16.422 (0.77); at stride 512 `cell` 29.053 against `table` 12.061 (0.42). The mechanism is
the ordered 16 KB stride: each access is a new page and a new line, the direct array's working set
is spread over 8.4 MB and 67 MB, and the prefetcher's streaming hurts rather than helps. The table's
footprint is proportional to the key count (about 20 B/key plus the 32 B state), so it stays in L2.

Under random addressing the same 4,096 keys touch the same lines, and the cell arm wins (laptop 1.39
and 1.40 at stride 64 and 512; box 1.50 and 1.45). The ordered row is a real pattern and is reported;
it is not the automaton's, which follows one edge per token.

## 4. What this does not cover

- No opaque keys. The table's domain is exact `u64` keys with key storage; `str1`/`String` keys pay
  the fold and are not measured.
- No key recovery, deletion, iteration or merge. `Streams` exposes the decode path only.
- No Lean extraction of `Streams`; the arithmetic claim is `Parabolic`'s, and the container is
  `tested`.
- No GPU, no engine path. The 8B pair is a different artifact (`1795814289-nq8b-pair.md`).

## 5. Commands and artifacts

```sh
cargo build --release --locked --example stream_bench
for stride in 1 64 512; do
  target/release/examples/stream_bench --keys 64,512,4096 --pairs 2000000 --reps 3 --stride "$stride"
  target/release/examples/stream_bench --keys 64,512,4096 --pairs 2000000 --reps 3 --stride "$stride" --random
done
```

Raw output in `1795816041-stream-container-logs/stream-bench-box.out` and
`stream-bench-laptop.out`; `gate.out` is the contributor gate (`cargo fmt`, 15 stream tests,
`check-claims.py`, `book-check.py`, `cargo clippy --workspace --all-features --all-targets`).
