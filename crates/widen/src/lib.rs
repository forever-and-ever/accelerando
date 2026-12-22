#![no_std]
#![doc = include_str!("../README.md")]

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use family::Source;

/// Writes the Latin-1 code points, one UTF-16 code unit per byte.
/// Leaves the remainder of the destination unchanged.
///
/// # Panics
///
/// Panics if the destination is shorter than the source.
#[inline]
pub fn convert_latin1_to_utf16(src: &[u8], dst: &mut [u16]) {
    widen(src, dst);
}

/// Writes a wider representation of each element in order.
/// Leaves the remainder of the destination unchanged.
///
/// # Panics
///
/// Panics if the destination is shorter than the source.
#[inline]
pub fn widen<S: Source<D>, D: From<S>>(src: &[S], dst: &mut [D]) {
    assert!(
        dst.len() >= src.len(),
        "Destination must not be shorter than the source."
    );
    // SAFETY: the destination has space for every element. The borrows are disjoint.
    if !unsafe { S::run(src, dst.as_mut_ptr()) } {
        for (out, &value) in dst.iter_mut().zip(src) {
            *out = D::from(value);
        }
    }
}

/// Appends widened elements directly to the vector's spare capacity.
///
/// # Panics
///
/// Panics on capacity overflow.
#[cfg(feature = "alloc")]
#[inline]
pub fn append<S: Source<D>, D: From<S>>(src: &[S], dst: &mut Vec<D>) {
    dst.reserve(src.len());
    let start = dst.spare_capacity_mut().as_mut_ptr().cast::<D>();
    // SAFETY: reserve ensures space. The disjoint spare capacity need not be initialized.
    if unsafe { S::run(src, start) } {
        // SAFETY: a successful run wrote precisely this many valid elements.
        unsafe { dst.set_len(dst.len() + src.len()) };
    } else {
        dst.extend(src.iter().copied().map(D::from));
    }
}

mod family {
    /// # Safety
    ///
    /// Success initializes exactly one D per source element, in order.
    /// Failure leaves the destination alone. Never read the destination.
    pub unsafe trait Source<D>: Copy {
        /// # Safety
        ///
        /// The destination must be disjoint and writable for `src.len()` elements.
        unsafe fn run(_: &[Self], _: *mut D) -> bool {
            false
        }
    }

    macro_rules! pair {
        ($s:ty, $d:ty, $kernel:ident) => {
            // SAFETY: the symbol writes just these types and touches no inactive lane.
            unsafe impl Source<$d> for $s {
                #[cfg(all(
                    target_os = "linux",
                    target_arch = "aarch64",
                    target_endian = "little",
                    target_pointer_width = "64",
                    any(target_feature = "sve", feature = "std"),
                    not(miri)
                ))]
                #[inline]
                unsafe fn run(src: &[Self], dst: *mut $d) -> bool {
                    unsafe extern "C" {
                        fn $kernel(src: *const $s, count: usize, dst: *mut $d);
                    }
                    if src.len() < 2048 / size_of::<$d>() || !super::arm::available() {
                        return false;
                    }
                    // SAFETY: SVE and at least 128 output sectors (26 required).
                    // The caller supplies natural alignment and disjoint live ranges.
                    unsafe { $kernel(src.as_ptr(), src.len(), dst) };
                    true
                }
            }
        };
    }

    pair!(u8, u16, accelerando_u8_16);
    pair!(i8, i16, accelerando_i8_16);
    pair!(u8, u32, accelerando_u8_32);
    pair!(i8, i32, accelerando_i8_32);
    pair!(u16, u32, accelerando_u16_32);
    pair!(i16, i32, accelerando_i16_32);
    pair!(u8, u64, accelerando_u8_64);
    pair!(i8, i64, accelerando_i8_64);
    pair!(u16, u64, accelerando_u16_64);
    pair!(i16, i64, accelerando_i16_64);
    pair!(u32, u64, accelerando_u32_64);
    pair!(i32, i64, accelerando_i32_64);
}

#[cfg(all(
    target_os = "linux",
    target_arch = "aarch64",
    target_endian = "little",
    target_pointer_width = "64",
    any(target_feature = "sve", feature = "std"),
    not(miri)
))]
mod arm {
    use core::arch::global_asm;

    #[cfg(not(target_feature = "sve"))]
    extern crate std;

    global_asm!(include_str!("widen.S"), options(raw));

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
}
