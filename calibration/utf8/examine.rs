//! Cross the assembly, dispatcher, borrow, and diagnostic boundaries.
use accelerando_utf8::{basic, from_utf8, is_valid, is_valid_dense};
use std::{slice, str};

unsafe extern "C" {
    fn guarded(probe: extern "C" fn(*const u8, usize));
    fn accelerando_utf8(data: *const u8, n: usize) -> u64;
    fn accelerando_utf8_auto(data: *const u8, n: usize) -> u64;
    fn accelerando_utf8_brake(data: *const u8, n: usize) -> u64;
    fn accelerando_utf8_mosaic(data: *const u8, n: usize) -> u64;
}

fn compare(b: &[u8]) {
    let expected = str::from_utf8(b);
    let valid = expected.is_ok();
    if std::is_x86_feature_detected!("avx2") {
        // SAFETY: this CPU supports AVX2 and all entries take any live slice.
        unsafe {
            assert_eq!(accelerando_utf8(b.as_ptr(), b.len()), u64::from(valid));
            assert_eq!(accelerando_utf8_auto(b.as_ptr(), b.len()), u64::from(valid));
            assert_eq!(
                accelerando_utf8_brake(b.as_ptr(), b.len()),
                u64::from(valid)
            );
            assert_eq!(
                accelerando_utf8_mosaic(b.as_ptr(), b.len()),
                u64::from(valid)
            );
        }
    }
    assert_eq!(is_valid(b), valid);
    assert_eq!(is_valid_dense(b), valid);
    assert_eq!(from_utf8(b), expected);
    let basic = basic::from_utf8(b);
    assert_eq!(basic.is_ok(), valid);
    assert_eq!(basic::from_utf8_dense(b), basic);
    if let Ok(s) = basic {
        assert_eq!(s.as_ptr(), b.as_ptr());
        assert_eq!(s.len(), b.len());
    }
}

extern "C" fn boundary(ptr: *const u8, len: usize) {
    // SAFETY: guarded provides len initialized bytes until the callback returns.
    let b = unsafe { slice::from_raw_parts(ptr, len) };
    compare(b);
    let mut copy = b.to_vec();
    let first = copy.as_ptr();
    let mutable = basic::from_utf8_mut(&mut copy);
    assert_eq!(mutable.is_ok(), str::from_utf8(b).is_ok());
    if let Ok(s) = mutable {
        assert_eq!(s.as_ptr(), first);
        assert_eq!(s.len(), len);
    }
    assert_eq!(copy, b);
}

fn main() {
    // SAFETY: boundary keeps no references to the guarded pages.
    unsafe { guarded(boundary) };
    let scalars: String = ('\0'..=char::MAX).collect();
    compare(scalars.as_bytes());
    let edges = [
        0, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xe1, 0xec,
        0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5, 0xff,
    ];
    let mut bytes = [b'a'; 2304];
    for index in 0..edges.len().pow(4) {
        let start = index % 64;
        let offset = [14, 31, 61, 125, 510, 511, 1025, 1599][(index / 64) % 8];
        let at = start + offset;
        let mut code = index;
        for byte in &mut bytes[at..at + 4] {
            *byte = edges[code % edges.len()];
            code /= edges.len();
        }
        compare(&bytes[start..at + 4]);
        compare(&bytes[start..at + 517]);
        bytes[at..at + 4].fill(b'a');
    }
    for n in [
        32, 33, 34, 35, 65, 127, 128, 510, 511, 512, 513, 703, 704, 705, 1599, 1600, 2176,
    ] {
        for i in 0..n {
            let start = i % 64;
            bytes[start + i] = 0xff;
            compare(&bytes[start..start + n]);
            bytes[start + i] = b'a';
        }
    }
    // Cross the probe, both sweep fronts and the tail with a four-byte scalar.
    let mut field = vec![b'x'; 33344];
    for n in 32767..=33024 {
        let seam = n - 3584 - 64 * ((n - 3521) / 128);
        let src = &mut field[n % 64..][..n];
        for cut in [64, 320, 448, 576, seam, n - 3584, n - 64] {
            for k in 1..4 {
                let start = cut - k;
                src[start..start + 4].copy_from_slice("𐀀".as_bytes());
                compare(src);
                src[start + 1] = 0x8f;
                compare(src);
                src[start..start + 4].fill(b'x');
            }
        }
    }
    for n in [32768, 32769, 32832, 32833] {
        for i in 0..n {
            let src = &mut field[i % 64..][..n];
            src[i] = 0xff;
            assert!(!is_valid_dense(src));
            src[i] = b'x';
        }
    }
    println!(
        "UTF-8 boundaries, scalars and {} edge windows; AVX2: {}",
        edges.len().pow(4),
        std::is_x86_feature_detected!("avx2")
    );
}
