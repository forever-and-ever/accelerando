#![no_std]
#![doc = include_str!("../README.md")]

use core::str::{Utf8Error, from_utf8 as standard, from_utf8_unchecked};

#[cfg(all(
    target_os = "linux",
    target_arch = "aarch64",
    target_endian = "little",
    target_pointer_width = "64",
    any(target_feature = "sve", feature = "std"),
    not(miri)
))]
mod arm;

/// Tests every byte, including NUL, against the ASCII range 0..=127.
#[inline]
pub fn is_ascii(bytes: &[u8]) -> bool {
    scan(bytes).unwrap_or_else(|| bytes.is_ascii())
}

/// Borrows the original slice as a string, with a fast path for long ASCII records.
///
/// # Errors
///
/// Returns the standard validator's error on the original slice for invalid UTF-8.
#[inline]
pub fn from_utf8(bytes: &[u8]) -> Result<&str, Utf8Error> {
    if scan(bytes) == Some(true) {
        // SAFETY: the scanner accepted every byte as a one-byte UTF-8 scalar.
        return Ok(unsafe { from_utf8_unchecked(bytes) });
    }
    standard(bytes)
}

// Even an aligned slice of this length touches 176 sectors.
const MIN_BYTES: usize = 2816;

#[inline]
fn scan(bytes: &[u8]) -> Option<bool> {
    if bytes.len() < MIN_BYTES {
        return None;
    }
    #[cfg(all(
        target_os = "linux",
        target_arch = "aarch64",
        target_endian = "little",
        target_pointer_width = "64",
        any(target_feature = "sve", feature = "std"),
        not(miri)
    ))]
    if !bytes[..64].is_ascii() {
        return Some(false);
    } else if arm::available() {
        // SAFETY: a Rust slice is readable and does not wrap. The length check
        // supplies 176 sectors, and the current CPU supports SVE.
        return Some(unsafe { arm::check(bytes) });
    }
    None
}
