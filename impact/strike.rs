use std::str::{Utf8Error, from_utf8, from_utf8_unchecked};

pub fn compat(bytes: &[u8]) -> Result<&str, Utf8Error> {
    simdutf8::compat::from_utf8(bytes).or_else(|_| from_utf8(bytes))
}

unsafe extern "C" {
    pub fn fold16(page: *const u8) -> u8;
    pub fn fold32(page: *const u8) -> u8;
}

#[inline]
pub fn strike(bytes: &[u8]) -> Result<&str, Utf8Error> {
    if bytes.len() < 64 {
        return from_utf8(bytes);
    }
    if bytes.len() < 4096 || !is_x86_feature_detected!("avx2") {
        return compat(bytes);
    }
    let mut rest = bytes;
    while rest.len() >= 4096 {
        // SAFETY: AVX2 detected. Both functions read only the first 4096
        // bytes. The stride preserves the 16-byte alignment fold16 needs.
        let all_ascii = unsafe {
            if rest.as_ptr().align_offset(16) == 0 {
                fold16(rest.as_ptr())
            } else {
                fold32(rest.as_ptr())
            }
        };
        if all_ascii == 0 {
            break;
        }
        rest = &rest[4096..];
    }
    if !rest.is_empty() && simdutf8::compat::from_utf8(rest).is_err() {
        // Recover the standard error type and offsets in the original slice.
        return from_utf8(bytes);
    }
    // SAFETY: an ASCII prefix ends on a scalar boundary and the suffix
    // is either empty or validated by simdutf8.
    Ok(unsafe { from_utf8_unchecked(bytes) })
}
