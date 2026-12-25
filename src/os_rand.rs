//! Windows CSPRNG adapter for `map::hashtrinity::crypto::rand_bytes`.
//!
//! `#![forbid(unsafe_code)]` covers the crypto module, so the OS FFI call lives here behind a
//! safe `fill` wrapper. `BCryptGenRandom` with `BCRYPT_USE_SYSTEM_PREFERRED_RNG` is the documented
//! Windows CNG system-preferred RNG and needs no algorithm handle.

use std::ffi::c_void;

type NtStatus = i32;
type BcryptAlgHandle = *mut c_void;

const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 0x0000_0002;

#[link(name = "bcrypt")]
unsafe extern "system" {
    fn BCryptGenRandom(
        h_algorithm: BcryptAlgHandle,
        pb_buffer: *mut u8,
        cb_buffer: u32,
        dw_flags: u32,
    ) -> NtStatus;
}

/// Fills `buf` with bytes from the Windows system-preferred CSPRNG.
///
/// Panics if the OS refuses the request; every crypto caller already treats an entropy failure as
/// fatal, as the Unix `/dev/urandom` path did.
pub(crate) fn fill(buf: &mut [u8]) {
    for chunk in buf.chunks_mut(u32::MAX as usize) {
        let status = unsafe {
            BCryptGenRandom(
                std::ptr::null_mut(),
                chunk.as_mut_ptr(),
                u32::try_from(chunk.len()).expect("chunk length fits u32"),
                BCRYPT_USE_SYSTEM_PREFERRED_RNG,
            )
        };
        assert_eq!(status, 0, "BCryptGenRandom failed: NTSTATUS {status:#x}");
    }
}
