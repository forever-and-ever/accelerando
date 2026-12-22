//! Typed Rust consumers for a static one-vCPU AArch64 probe.

use accelerando_widen::{append, convert_latin1_to_utf16, widen};
use encoding_rs::mem::convert_latin1_to_utf16 as library;
use std::arch::is_aarch64_feature_detected;
use std::ffi::c_void;
use std::hint::black_box;
use std::slice::{from_raw_parts, from_raw_parts_mut};

unsafe extern "C" {
    fn measure();
}

// Each harness entry supplies disjoint, naturally aligned arrays of
// equal length. Exposing that equality to Rust avoids two redundant
// lengths and gives the zip loop the same information as the assembly.
macro_rules! pair {
    ($tag:ident, $s:ty, $d:ty) => {
        mod $tag {
            use super::*;

            #[unsafe(export_name = concat!("rust_", stringify!($tag)))]
            unsafe extern "C" fn plain(p: *const c_void, n: usize, q: *mut c_void) {
                // SAFETY: the harness supplies n live elements in each array.
                let src = unsafe { from_raw_parts(p.cast::<$s>(), n) };
                // SAFETY: q is writable, with no borrowed alias.
                let dst = unsafe { from_raw_parts_mut(q.cast::<$d>(), n) };
                for (out, &x) in dst.iter_mut().zip(src) {
                    *out = <$d>::from(x);
                }
            }

            #[unsafe(export_name = concat!("wide_", stringify!($tag)))]
            unsafe extern "C" fn fast(p: *const c_void, n: usize, q: *mut c_void) {
                // SAFETY: same ranges as plain.
                let src = unsafe { from_raw_parts(p.cast::<$s>(), n) };
                // SAFETY: q is writable, with no borrowed alias.
                let dst = unsafe { from_raw_parts_mut(q.cast::<$d>(), n) };
                widen(src, dst);
            }

            pub(super) fn check() {
                let input: Vec<$s> = (0..4100).map(|n| (n * 91389) as $s).collect();
                let h = 2048 / size_of::<$d>();
                for n in [0, 1, h - 1, h, h + 1, 4093] {
                    let src = &input[7..7 + n];
                    let mut want = vec![1; 3];
                    want.extend(src.iter().copied().map(<$d>::from));
                    let mut dest = Vec::with_capacity(1);
                    dest.extend([1; 3]);
                    append(src, &mut dest);
                    assert_eq!(dest, want);
                    dest.resize(n + 10, 1);
                    dest[3..3 + n].fill(0);
                    widen(src, &mut dest[3..]);
                    want.extend([1; 7]);
                    assert_eq!(dest, want);
                }
            }
        }
    };
}

pair!(u8_16, u8, u16);
pair!(i8_16, i8, i16);
pair!(u8_32, u8, u32);
pair!(i8_32, i8, i32);
pair!(u16_32, u16, u32);
pair!(i16_32, i16, i32);
pair!(u8_64, u8, u64);
pair!(i8_64, i8, i64);
pair!(u16_64, u16, u64);
pair!(i16_64, i16, i64);
pair!(u32_64, u32, u64);
pair!(i32_64, i32, i64);

#[unsafe(no_mangle)]
unsafe extern "C" fn encode(p: *const c_void, n: usize, q: *mut c_void) {
    // SAFETY: same disjoint arrays as the u8_16 probe.
    let input = unsafe { from_raw_parts(p.cast::<u8>(), n) };
    // SAFETY: q has space for the same number of u16s.
    let out = unsafe { from_raw_parts_mut(q.cast::<u16>(), n) };
    library(input, out);
}

fn collected(bytes: &[u8]) -> Vec<u16> {
    bytes.iter().copied().map(u16::from).collect()
}

fn allocated(bytes: &[u8]) -> Vec<u16> {
    let mut out = vec![0; bytes.len()];
    library(bytes, &mut out);
    out
}

fn widened(bytes: &[u8]) -> Vec<u16> {
    let mut out = Vec::new();
    append(bytes, &mut out);
    out
}

macro_rules! allocate {
    ($run:ident, $consumer:ident) => {
        #[unsafe(no_mangle)]
        unsafe extern "C" fn $run(p: *const c_void, n: usize, _: *mut c_void) {
            // SAFETY: p holds n input bytes for the duration of this call.
            let input = unsafe { from_raw_parts(p.cast::<u8>(), n) };
            drop(black_box($consumer(input)));
        }
    };
}

allocate!(collect_vec, collected);
allocate!(encode_vec, allocated);
allocate!(append_vec, widened);

fn main() {
    assert!(is_aarch64_feature_detected!("sve"));
    u8_16::check();
    i8_16::check();
    u8_32::check();
    i8_32::check();
    u16_32::check();
    i16_32::check();
    u8_64::check();
    i8_64::check();
    u16_64::check();
    i16_64::check();
    u32_64::check();
    i32_64::check();
    let src: Vec<_> = (0_u8..=255).cycle().take(8193).collect();
    for length in [0, 7, 1023, 1024, 1025, 4096, 8193] {
        let input = &src[..length];
        let answer = allocated(input);
        assert_eq!(widened(input), answer);
        assert_eq!(collected(input), answer);
        let mut dest = vec![351; length + 1];
        convert_latin1_to_utf16(input, &mut dest);
        assert_eq!(dest[length], 351);
        assert_eq!(&dest[..length], answer);
    }
    // SAFETY: the linked driver calls the checked length and alignment matrix.
    unsafe { measure() };
}
