use core::arch::global_asm;

#[cfg(not(target_feature = "avx2"))]
extern crate std;

global_asm!(include_str!("avx2.S"), options(raw));

unsafe extern "C" {
    fn accelerando_utf8(data: *const u8, len: usize) -> u64;
    fn accelerando_utf8_auto(data: *const u8, len: usize) -> u64;
}

#[inline]
pub(super) fn available() -> bool {
    #[cfg(target_feature = "avx2")]
    {
        true
    }
    #[cfg(not(target_feature = "avx2"))]
    {
        std::is_x86_feature_detected!("avx2")
    }
}

/// # Safety
///
/// Requires usable AVX2, including OS support for YMM state.
#[inline]
pub(super) unsafe fn check(bytes: &[u8], dense: bool) -> bool {
    // SAFETY: the live slice satisfies both System V entry contracts.
    unsafe {
        if dense && bytes.len() >= 128 {
            accelerando_utf8(bytes.as_ptr(), bytes.len()) == 1
        } else {
            accelerando_utf8_auto(bytes.as_ptr(), bytes.len()) == 1
        }
    }
}
