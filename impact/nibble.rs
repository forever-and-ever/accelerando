use std::arch::x86_64::{
    _mm_loadu_si128, _mm256_broadcastsi128_si256, _mm256_cvtepu8_epi16, _mm256_set1_epi16,
    _mm256_shuffle_epi8, _mm256_srli_epi16, _mm256_storeu_si256,
};

const DIGITS: &[u8; 16] = b"0123456789abcdef";

pub fn encode<T: AsRef<[u8]>>(input: T) -> String {
    let bytes = input.as_ref();
    let size = 2 * bytes.len();
    let mut output = Vec::with_capacity(size);
    if bytes.len() >= 16 && is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2, at least one full group, 2n fresh bytes. Widen writes
        // the whole allocation prefix before it becomes a slice.
        unsafe {
            widen(bytes, output.as_mut_ptr());
            output.set_len(size);
        }
    } else {
        for &x in bytes {
            output.push(DIGITS[usize::from(x >> 4)]);
            output.push(DIGITS[usize::from(x & 15)]);
        }
    }
    // SAFETY: both paths emit only bytes selected from DIGITS.
    unsafe { String::from_utf8_unchecked(output) }
}

// Requires AVX2, n >= 16 and a disjoint writable output of size 2n.
#[target_feature(enable = "avx2")]
unsafe fn widen(bytes: &[u8], output: *mut u8) {
    // SAFETY: the complete table is 16 bytes.
    let lut = _mm256_broadcastsi128_si256(unsafe { _mm_loadu_si128(DIGITS.as_ptr().cast()) });
    let spread = _mm256_set1_epi16(0x1001);
    let last = bytes.len() - 16;
    let group = |i: usize| {
        // SAFETY: i <= n - 16. Both accesses may be unaligned.
        let src = unsafe { _mm_loadu_si128(bytes.as_ptr().add(i).cast()) };
        let x = _mm256_cvtepu8_epi16(src);
        // ((x * 0x1001) mod 2^16) >> 4 = (x & 15) * 256 + (x >> 4).
        let split;
        // SAFETY: AVX2. Register-only wrapping multiplication; LLVM
        // otherwise replaces this operation with a shift and OR.
        unsafe {
            std::arch::asm!(
                "vpmullw {dst}, {x}, {spread}",
                x = in(ymm_reg) x, spread = in(ymm_reg) spread,
                dst = lateout(ymm_reg) split,
                options(pure, nomem, nostack, preserves_flags)
            );
        }
        let digits = _mm256_shuffle_epi8(lut, _mm256_srli_epi16::<4>(split));
        // SAFETY: 2i + 32 <= 2n, and the output is disjoint from the input.
        unsafe { _mm256_storeu_si256(output.add(2 * i).cast(), digits) };
    };
    let mut i = 0;
    while i <= last {
        group(i);
        i += 16;
    }
    if i < bytes.len() {
        // Overlap repeats the same digits at the same offsets.
        group(last);
    }
}
