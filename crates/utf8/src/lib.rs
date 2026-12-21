#![no_std]
#![doc = include_str!("../README.md")]

use core::str::{self, Utf8Error};

pub mod basic;

#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    target_pointer_width = "64",
    any(target_feature = "avx2", feature = "std"),
    not(miri)
))]
mod x86;

#[inline]
fn scan(bytes: &[u8], dense: bool) -> Option<bool> {
    if bytes.len() < 32 {
        return bytes.is_ascii().then_some(true);
    }
    #[cfg(all(
        target_os = "linux",
        target_arch = "x86_64",
        target_pointer_width = "64",
        any(target_feature = "avx2", feature = "std"),
        not(miri)
    ))]
    if x86::available() {
        // SAFETY: the CPU and OS support AVX2. Both entries take an
        // unaligned slice and read no padding.
        return Some(unsafe { x86::check(bytes, dense) });
    }
    let _ = dense;
    None
}

/// Returns whether the entire slice is well-formed UTF-8.
#[inline]
pub fn is_valid(bytes: &[u8]) -> bool {
    scan(bytes, false).unwrap_or_else(|| str::from_utf8(bytes).is_ok())
}

/// Like [`is_valid`], skipping the ASCII search on long inputs.
/// Use for predominantly multibyte text. ASCII is still accepted.
#[inline]
pub fn is_valid_dense(bytes: &[u8]) -> bool {
    scan(bytes, true).unwrap_or_else(|| str::from_utf8(bytes).is_ok())
}

/// Borrows a UTF-8 string without copying.
///
/// # Errors
///
/// Returns the same error as [`core::str::from_utf8`] on the original slice.
#[inline]
pub fn from_utf8(bytes: &[u8]) -> Result<&str, Utf8Error> {
    if scan(bytes, false) == Some(true) {
        // SAFETY: the same immutable slice passed ASCII or AVX2 validation.
        return Ok(unsafe { str::from_utf8_unchecked(bytes) });
    }
    str::from_utf8(bytes)
}
