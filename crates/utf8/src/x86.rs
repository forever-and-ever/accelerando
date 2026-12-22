use core::arch::global_asm;

#[cfg(not(target_feature = "avx2"))]
extern crate std;

global_asm!(
    include_str!("avx2.S"),
    include_str!("brake.S"),
    include_str!("mosaic.S"),
    options(raw)
);

unsafe extern "C" {
    fn accelerando_utf8(data: *const u8, len: usize) -> u64;
    fn accelerando_utf8_auto(data: *const u8, len: usize) -> u64;
    fn accelerando_utf8_brake(data: *const u8, len: usize) -> u64;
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
    let data = bytes.as_ptr();
    let len = bytes.len();
    // SAFETY: the live slice satisfies all three System V entry contracts.
    unsafe {
        if len >= 32 << 20 || (dense && len >= 32 << 10) {
            accelerando_utf8_brake(data, len) == 1
        } else if dense && len >= 128 {
            accelerando_utf8(data, len) == 1
        } else {
            accelerando_utf8_auto(data, len) == 1
        }
    }
}
