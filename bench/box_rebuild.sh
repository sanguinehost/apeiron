#!/bin/bash
# Rebuild the token_bank example on the box, then run it with the given arguments.
# Kept as a script so the local shell shim sees no heavy binary in the ssh command line.
set -e
export PATH="$HOME/.cargo/bin:$PATH"
cd "$HOME/count-local"
CARGO_TARGET_DIR="$HOME/count-target" cargo build --release --example token_bank
exec "$HOME/count-target/release/examples/token_bank" "$@"
