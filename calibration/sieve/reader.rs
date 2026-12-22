//! The measured functions use one signature to share an indirect caller.
use accelerando_sieve::{from_utf8 as fast, is_ascii};
use simdutf8::{basic, compat};
use std::str::from_utf8;

unsafe extern "C" {
    fn accelerando_sieve(data: *const u8, n: usize) -> u32;
    fn check_worker();
}

pub type Reader = fn(&[u8], &mut String) -> bool;

macro_rules! read {
    ($name:ident,$bytes:ident,$out:ident,$body:expr) => {
        // SAFETY: unique link names for the measured functions.
        #[unsafe(no_mangle)]
        #[inline(never)]
        fn $name($bytes: &[u8], $out: &mut String) -> bool {
            $body
        }
    };
}

read!(bare, b, _out, {
    // SAFETY: the single worker requires SVE and admits only whole long slices.
    unsafe { accelerando_sieve(b.as_ptr(), b.len()) == 1 }
});
read!(reference, b, _out, b.is_ascii());
read!(public, b, _out, is_ascii(b));
read!(std_read, b, _out, from_utf8(b).is_ok());
read!(pre_read, b, _out, control::filter(b).is_ok());
read!(same_read, b, _out, control::same(b).is_ok());
read!(basic_read, b, _out, basic::from_utf8(b).is_ok());
read!(compat_read, b, _out, compat::from_utf8(b).is_ok());
read!(sieve_read, b, _out, fast(b).is_ok());

macro_rules! merge {
    ($name:ident,$decode:ident,$arm:ident) => {
        read!($name, b, out, {
            out.clear();
            $arm::Message::merge(out, b).is_ok()
        });
        read!($decode, b, out, {
            let Ok(value) = <String as $arm::Message>::decode(b) else {
                return false;
            };
            *out = value;
            true
        });
    };
}

merge!(std_merge, std_decode, prost_std);
merge!(pre_merge, pre_decode, prost_pre);
merge!(same_merge, same_decode, prost_same);
merge!(compat_merge, compat_decode, prost_compat);
merge!(basic_merge, basic_decode, prost_basic);
merge!(sieve_merge, sieve_decode, prost_sieve);

pub const SCANS: [Reader; 3] = [bare, reference, public];
pub const VALIDATORS: [Reader; 6] = [
    std_read,
    pre_read,
    same_read,
    compat_read,
    basic_read,
    sieve_read,
];
pub const MERGERS: [Reader; 6] = [
    std_merge,
    pre_merge,
    same_merge,
    compat_merge,
    basic_merge,
    sieve_merge,
];
pub const DECODERS: [Reader; 6] = [
    std_decode,
    pre_decode,
    same_decode,
    compat_decode,
    basic_decode,
    sieve_decode,
];

pub fn verify() {
    assert!(std::arch::is_aarch64_feature_detected!("sve"));
    // SAFETY: the worker has SVE. The C check owns its protected mappings.
    unsafe { check_worker() };
    let mut storage = [b'~'; 8320];
    for start in 0..64 {
        for n in (2816..3008).chain([0, 1, 15, 64, 127, 2815, 4095, 4096, 8192]) {
            let b = &mut storage[start..start + n];
            let check = |data: &[u8]| {
                let ascii = data.is_ascii();
                assert_eq!(is_ascii(data), ascii);
                assert_eq!(fast(data), from_utf8(data));
                if data.len() >= 2816 {
                    assert_eq!(bare(data, &mut String::new()), ascii);
                }
            };
            check(b);
            if n != 0 {
                for i in [0, n - 1, (n * 137 + start * 31) % n, n / 2] {
                    for byte in [0, 127, 128, 240, 255] {
                        b[i] = byte;
                        check(b);
                    }
                    b[i] = b'~';
                }
            }
        }
    }
    for n in [512, 2816, 4111, 8192] {
        let input = &mut storage[..n];
        for i in [0, n / 2, n - 4] {
            input[i..i + 4].copy_from_slice("🦀".as_bytes());
            assert_eq!(fast(input), from_utf8(input));
            assert_eq!(fast(input).map(str::as_ptr), Ok(input.as_ptr()));
            input[i + 3] = 0;
            let mut invalid = vec![10, (n as u8 & 127) | 128, (n >> 7) as u8];
            invalid.extend_from_slice(input);
            assert_eq!(fast(input), from_utf8(input));
            for read in MERGERS {
                let mut out = String::from("before");
                assert!(!read(&invalid, &mut out) && out.is_empty());
            }
            for read in DECODERS {
                assert!(!read(&invalid, &mut String::new()));
            }
            input[i..i + 4].fill(b'~');
        }
    }
}
