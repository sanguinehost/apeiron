#![warn(missing_docs)]
#![warn(clippy::allow_attributes_without_reason)]

//! The two-slot algebra `R[x]/(x^2 - sigma)`, the growable tables built on it, and an integer
//! inference engine.
//!
//! [`Cell`] is the algebra: a pair over a ring with multiplication and norm form, and `Sigma`
//! selecting the elliptic, parabolic or hyperbolic face. The `Cell<i64>` word bodies are extracted
//! to Lean and refined to the canonical definitions (`proof/`). [`freq`] holds the executed tables
//! (`Table`, `CoordMap`, `FreqMap`); they are tested, and their refinement to the canonical
//! `Apeiron.Table` is open.
//!
//! | area | modules |
//! |---|---|
//! | algebra | `cell`, `scalar`, `numeric`, `kepler`, `carrier`, `exchange` |
//! | finite state | `stream`, `streams` |
//! | count fold | `count_fold`, `count_stream`, `token_bank`, `token_kn`, `doc_cache`, `match_head`, `session` |
//! | addressing and tables | `coord`, `fold`, `freq`, `table`, `keystore`, `merge`, `pepper` |
//! | engine | `format` (GGUF, quant unpacking, BPE), `engine`, `attn_cut`, `learn` |
//! | GPU | `simt`, `simt_nn`, `spirv`, `gpu` (feature `gpu`) |
//! | policy | `policy` |
//! | unaudited crypto | `aes`, `chacha`, `crypto`, `sha256` |
//!
//! `learn`, `attn_cut`, `carrier`, `exchange` and `kepler` are experiments: tested, with no
//! stability promise.

pub mod attn_cut;
pub mod carrier;
pub mod cell;
pub mod class_read;
pub mod count_fold;
pub mod count_stream;
/// AES-128, ChaCha20-Poly1305, SHA-3/SHAKE and SHA-256. Unaudited; see each module.
pub mod crypto;
pub mod doc_cache;
pub mod engine;
pub mod exchange;
pub mod format;
/// The GPU stack: the SPIR-V kernel builders (`simt`, `nn`), the SPIR-V fragment checker
/// (`spirv`), and behind the `gpu` feature the Vulkan runtime and the decode path.
pub mod gpu;
pub mod kepler;
/// Training, finetuning and quantization.
pub mod learn;
/// Every `K -> V` map in the crate and the key addressing it rests on.
pub mod map;
/// The positional match head: the last occurrence of a token context and its continuation.
pub mod match_head;
pub mod numeric;
/// The elliptic read: rotated token phases bundled into a grid cell, counted.
pub mod phase;
pub mod policy;
pub mod scalar;
/// The session store: declared facts, gated implicit counts, a delta log and rollback.
pub mod session;
/// The trichotomy streaming states: the finite-state units over [`cell`].
pub mod stream;
/// Many [`stream`] states addressed by key, indexed by the hashtrinity table.
pub mod streams;
/// The token bank: many small hashed n-gram tables over a token stream, one gate.
pub mod token_bank;
/// The token-level Kneser–Ney fold: the base the token bank's gate is measured against.
pub mod token_kn;

/// Coordinate and packed-key derives, available with the `derive` feature.
#[cfg(feature = "derive")]
pub use apeiron_derive::{Coord, Packed};

pub use carrier::{
    conservative_density_step, diffusive_flux_half, diffusive_line3_step, point_density,
    point_flux, DensityLine3,
};
pub use cell::{Cell, Sigma};
pub use exchange::{accept_derived_impulse, elastic_exchange, exchange_impulse, Exchange};
pub use map::freq;
pub use map::pepper::{process_pepper, set_process_pepper};
pub use map::table::{StorageError, Table};
