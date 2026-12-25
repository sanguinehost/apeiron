//! The linear product wrappers (`gpu::nn::fwd::linear_fwd_dispatch` and the two adjoints) on the
//! bf16 face of the engine GEMM against an f64 reference.
//!
//! The old scalar f32 tiled GEMM that required bit-identical `mul_add` words was deleted when the
//! linear products moved to the bf16 cooperative-matrix face (`OPF = 1`). The current contract is
//! the face's own: operands are narrowed to bf16 once (`u = 2^-8`) and accumulated in f32, so the
//! relative error is bounded by `2.2*2^-8 + k*2^-24` of `sum_k |a||b|`. These small shapes exercise
//! the three wrappers, including ragged tile edges and short K escapes, without retaining the
//! deleted kernel's bit-identical claim.
//!
//! ```text
//! cargo test --features gpu --test gpu_linear_tiled -- --nocapture
//! ```
#![cfg(feature = "gpu")]
#![allow(
    clippy::all,
    clippy::pedantic,
    clippy::allow_attributes_without_reason,
    missing_docs,
    reason = "GPU product test; lint profile follows the gpu_linear_fwd/gpu_linear_bwd tests"
)]

use nous::gpu::decode::{rec_step, GpuCtx, Step};
use nous::gpu::nn::fwd::linear_fwd_dispatch;
use nous::gpu::nn::{linear_bwd_input_dispatch, linear_bwd_weight_dispatch};
use nous::gpu::vulkan::*;

/// Fixed-seed LCG (Knuth's MMIX constants), uniform in `[-0.5, 0.5)`.
struct Lcg(u64);

impl Lcg {
    fn unit(&mut self) -> f32 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let u = (self.0 >> 11) as f64 / (1u64 << 53) as f64;
        (u - 0.5) as f32
    }
}

fn fill(len: usize, seed: u64) -> Vec<f32> {
    let mut rng = Lcg(seed);
    (0..len).map(|_| rng.unit()).collect()
}

/// Relative error against the f64 product, normalized by `sum_k |a||b|`.
fn rel_err(got: &[f32], exact: &[f64], mag: &[f64], label: &str) -> f64 {
    let mut worst = 0.0f64;
    let mut at = 0usize;
    for (i, ((&g, &e), &m)) in got.iter().zip(exact).zip(mag).enumerate() {
        assert!(g.is_finite(), "{label}: non-finite output word {i}");
        let err = (f64::from(g) - e).abs() / m.max(1e-30);
        if err > worst {
            worst = err;
            at = i;
        }
    }
    println!("{label}: max relative error {worst:.3e} at word {at}");
    worst
}

fn fwd_ref(x: &[f32], w: &[f32], n: usize, i: usize, o: usize) -> (Vec<f64>, Vec<f64>) {
    let mut exact = vec![0.0; n * o];
    let mut mag = vec![0.0; n * o];
    for r in 0..n {
        for c in 0..o {
            let mut sum = 0.0f64;
            let mut m = 0.0f64;
            for k in 0..i {
                let (a, b) = (f64::from(x[r * i + k]), f64::from(w[c * i + k]));
                sum += a * b;
                m += a.abs() * b.abs();
            }
            exact[r * o + c] = sum;
            mag[r * o + c] = m;
        }
    }
    (exact, mag)
}

fn bwd_input_ref(dy: &[f32], w: &[f32], n: usize, i: usize, o: usize) -> (Vec<f64>, Vec<f64>) {
    let mut exact = vec![0.0; n * i];
    let mut mag = vec![0.0; n * i];
    for r in 0..n {
        for c in 0..i {
            let mut sum = 0.0f64;
            let mut m = 0.0f64;
            for k in 0..o {
                let (a, b) = (f64::from(dy[r * o + k]), f64::from(w[k * i + c]));
                sum += a * b;
                m += a.abs() * b.abs();
            }
            exact[r * i + c] = sum;
            mag[r * i + c] = m;
        }
    }
    (exact, mag)
}

fn bwd_weight_ref(dy: &[f32], x: &[f32], n: usize, i: usize, o: usize) -> (Vec<f64>, Vec<f64>) {
    let mut exact = vec![0.0; o * i];
    let mut mag = vec![0.0; o * i];
    for r in 0..o {
        for c in 0..i {
            let mut sum = 0.0f64;
            let mut m = 0.0f64;
            for k in 0..n {
                let (a, b) = (f64::from(dy[k * o + r]), f64::from(x[k * i + c]));
                sum += a * b;
                m += a.abs() * b.abs();
            }
            exact[r * i + c] = sum;
            mag[r * i + c] = m;
        }
    }
    (exact, mag)
}

/// Record `step` and copy its `count` f32 words back.
///
/// # Safety
/// Vulkan submission over caller-owned handles; `out` must hold `count` f32.
unsafe fn run(vk: &Vk, step: &Step, out: Handle, count: usize) -> Vec<f32> {
    let (rb, m) = vk
        .buffer(
            count as u64 * 4,
            BUFFER_USAGE_TRANSFER_DST,
            MEMORY_HOST_VISIBLE | MEMORY_HOST_COHERENT,
        )
        .expect("readback buffer");
    let cb = vk.command_buffer();
    vk.begin(cb);
    rec_step(vk, cb, step);
    vk.barrier(
        cb,
        STAGE_COMPUTE,
        STAGE_TRANSFER,
        ACCESS_SHADER_WRITE,
        ACCESS_TRANSFER_READ,
    );
    let region = BufferCopy {
        src_offset: 0,
        dst_offset: 0,
        size: (count * 4) as u64,
    };
    (vk.copy_buffer)(cb, out, rb, 1, &region);
    vk.barrier(
        cb,
        STAGE_TRANSFER,
        STAGE_HOST,
        ACCESS_TRANSFER_WRITE,
        ACCESS_HOST_READ,
    );
    check((vk.end_cb)(cb), "vkEndCommandBuffer");
    vk.submit_wait(cb);
    let p = vk.map(m).cast::<f32>();
    std::slice::from_raw_parts(p, count).to_vec()
}

fn bound(k: usize) -> f64 {
    2.2 / 256.0 + k as f64 / 16_777_216.0
}

fn gpu_identity() -> String {
    let out = std::process::Command::new("nvidia-smi")
        .args(["--query-gpu=name,driver_version", "--format=csv,noheader"])
        .output();
    match out {
        Ok(o) => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        Err(_) => "device name/driver unavailable (nvidia-smi absent)".to_string(),
    }
}

#[test]
fn linear_dispatch_products_match_bf16_bound() {
    let vk = match unsafe { Vk::load() } {
        Ok(vk) => vk,
        Err(e) => {
            println!("SKIP: No Vulkan device present: {e}");
            return;
        }
    };
    println!("device: {}", gpu_identity());
    let shapes = [
        ("1x1x1", 1usize, 1usize, 1usize),
        ("17x33x65", 17, 33, 65),
        ("64x64x64", 64, 64, 64),
        ("7x33x5", 7, 33, 5),
        ("100x129x47", 100, 129, 47),
    ];
    for &(label, n, i, o) in &shapes {
        let (g, _stage) = GpuCtx::new(&vk).expect("GpuCtx::new");
        let x = fill(n * i, 0x9e37_79b9_7f4a_7c15);
        let w = fill(o * i, 0x0123_4567_89ab_cdef);
        let dy = fill(n * o, 0xfeed_face_dead_beef);

        // forward: y = x * w^T
        let x_b = unsafe { g.up_f32(&x) };
        let w_b = unsafe { g.up_f32(&w) };
        let y_b = unsafe { g.dev(n * o * 4) };
        let step = unsafe { linear_fwd_dispatch(&g, x_b, w_b, y_b, n as u32, i as u32, o as u32) };
        let got = unsafe { run(&vk, &step, y_b, n * o) };
        let (exact, mag) = fwd_ref(&x, &w, n, i, o);
        let err = rel_err(&got, &exact, &mag, &format!("fwd {label}"));
        assert!(
            err <= bound(i),
            "fwd {label}: {err:.3e} exceeds the bf16 bound {:.3e}",
            bound(i)
        );

        // backward input adjoint: dx = dy * w
        let dy_b = unsafe { g.up_f32(&dy) };
        let dx_b = unsafe { g.dev(n * i * 4) };
        let step =
            unsafe { linear_bwd_input_dispatch(&g, dy_b, w_b, dx_b, n as u32, i as u32, o as u32) };
        let got = unsafe { run(&vk, &step, dx_b, n * i) };
        let (exact, mag) = bwd_input_ref(&dy, &w, n, i, o);
        let err = rel_err(&got, &exact, &mag, &format!("bwd-in {label}"));
        assert!(
            err <= bound(o),
            "bwd-in {label}: {err:.3e} exceeds the bf16 bound {:.3e}",
            bound(o)
        );

        // backward weight adjoint: dw = dy^T * x
        let dw_b = unsafe { g.dev(o * i * 4) };
        let step = unsafe {
            linear_bwd_weight_dispatch(&g, dy_b, x_b, dw_b, n as u32, i as u32, o as u32)
        };
        let got = unsafe { run(&vk, &step, dw_b, o * i) };
        let (exact, mag) = bwd_weight_ref(&dy, &x, n, i, o);
        let err = rel_err(&got, &exact, &mag, &format!("bwd-w {label}"));
        assert!(
            err <= bound(n),
            "bwd-w {label}: {err:.3e} exceeds the bf16 bound {:.3e}",
            bound(n)
        );
    }
}
