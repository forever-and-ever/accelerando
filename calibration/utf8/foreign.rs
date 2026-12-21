//! Borrow adapters for the two C ABI controls in the Arrow comparison.

unsafe extern "C" {
    fn accelerando_utf8(ptr: *const u8, len: usize) -> u64;
    fn simdutf_validate_utf8(ptr: *const u8, len: usize) -> bool;
}

/// Original single-front assembly without the ASCII shortcut.
pub fn single(b: &[u8]) -> Result<&str, ()> {
    if !std::is_x86_feature_detected!("avx2") {
        return str::from_utf8(b).map_err(|_| ());
    }
    // SAFETY: AVX2 is enabled. The general validator takes unpadded slices.
    if unsafe { accelerando_utf8(b.as_ptr(), b.len()) } == 1 {
        // SAFETY: that same immutable slice was accepted.
        Ok(unsafe { str::from_utf8_unchecked(b) })
    } else {
        Err(())
    }
}

/// System simdutf, including its own architecture dispatch.
pub fn cpp(b: &[u8]) -> Result<&str, ()> {
    // SAFETY: the input is live through the call and needs no padding.
    if unsafe { simdutf_validate_utf8(b.as_ptr(), b.len()) } {
        // SAFETY: simdutf just validated all bytes of this slice.
        Ok(unsafe { str::from_utf8_unchecked(b) })
    } else {
        Err(())
    }
}
