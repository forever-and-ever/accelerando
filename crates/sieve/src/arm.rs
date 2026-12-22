use core::arch::global_asm;

#[cfg(not(target_feature = "sve"))]
extern crate std;

global_asm!(include_str!("sieve.S"), options(raw));

unsafe extern "C" {
    fn accelerando_sieve(data: *const u8, len: usize) -> u32;
}

#[inline]
pub(super) fn available() -> bool {
    #[cfg(target_feature = "sve")]
    {
        true
    }
    #[cfg(not(target_feature = "sve"))]
    {
        std::arch::is_aarch64_feature_detected!("sve")
    }
}

/// # Safety
///
/// Requires SVE and at least 176 occupied 16-byte sectors.
#[inline]
pub(super) unsafe fn check(bytes: &[u8]) -> bool {
    // SAFETY: pass the entire live slice to the hidden base-PCS symbol.
    unsafe { accelerando_sieve(bytes.as_ptr(), bytes.len()) == 1 }
}
