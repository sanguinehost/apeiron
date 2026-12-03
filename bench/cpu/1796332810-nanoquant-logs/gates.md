# Gate commands and host

The Cargo gate logs ran on the OVH box (`ubuntu@139.99.223.161`, tree
`~/Workspace/apeiron-nq`, 8 vCPU EPYC Milan, 32 GiB) under `~/bin/adg run --`, not on the
laptop. The laptop's `agent-guard` cap was below 1 GiB `MemAvailable` during the session.

| log | command | result |
| --- | --- | --- |
| `gate-fmt3.log` | `cargo fmt --all -- --check` | exit 0 |
| `gate-serve-test3.log` | `cd serve && cargo test --release --locked` | 30 passed |
| `gate-serve-clippy3.log` | `cd serve && cargo clippy --release --locked -- -D warnings` | exit 0 |
| `gate-import-test.log` | `cargo test --release --locked --example nq_import` | 2 passed |
| `gate-import-clippy.log` | `cargo clippy --release --locked --example nq_import -- -D warnings -A dead_code` | exit 0 |
| `gate-no-default3.log` | `cargo check --no-default-features --example nq_import -j 1` then `cargo check --no-default-features --examples -j 1` | first exit 101 (Cargo: target requires `engine`); second exit 101 on `examples/count_accept.rs` |

`-A dead_code` on the importer clippy covers four pre-existing library warnings that the
example-only target does not use; the workspace clippy target is the contributor gate and is not
run in this receipt. The `gate-no-default3.log` shows that `nq_import` is no longer a source
error: the explicit request is refused by its `required-features = ["engine"]` declaration, and
the `--examples` run stops on the pre-existing `count_accept` example, which has no
`[[example]]` table.
