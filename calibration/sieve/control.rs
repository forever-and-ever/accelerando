//! The stock ASCII prefilter with and without Sieve's admission policy.

use std::str::{Utf8Error, from_utf8 as standard, from_utf8_unchecked};

#[inline]
pub fn filter(bytes: &[u8]) -> Result<&str, Utf8Error> {
    if bytes.is_ascii() {
        // SAFETY: every byte encodes a one-byte scalar.
        return Ok(unsafe { from_utf8_unchecked(bytes) });
    }
    standard(bytes)
}

#[inline]
pub fn same(bytes: &[u8]) -> Result<&str, Utf8Error> {
    if bytes.len() >= 2816
        && bytes[..64].is_ascii()
        && std::arch::is_aarch64_feature_detected!("sve")
    {
        return filter(bytes);
    }
    standard(bytes)
}
