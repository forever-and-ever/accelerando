#[inline]
fn clean_run(bytes: &[u8]) -> usize {
    #[cfg(all(feature = "std", target_arch = "x86_64"))]
    if bytes.len() >= 32 && std::is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2 detected and at least 32 bytes available.
        return unsafe { clean_run_avx2(bytes) };
    }
    0
}

#[cfg(all(feature = "std", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
unsafe fn clean_run_avx2(bytes: &[u8]) -> usize {
    use core::arch::x86_64::*;

    // Saturating subtraction maps controls to 0, quote to 3 and backslash
    // to 61. Those are the only fixed points of this byte shuffle.
    let lut = _mm_setr_epi8(0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0);
    let table = _mm256_broadcastsi128_si256(lut);
    let last = bytes.len() - 32;
    let mut i = 0;
    loop {
        // SAFETY: i <= last. Unaligned reads are allowed.
        let x = unsafe { _mm256_loadu_si256(bytes.as_ptr().add(i).cast()) };
        let y = _mm256_subs_epu8(x, _mm256_set1_epi8(31));
        let hits = _mm256_cmpeq_epi8(y, _mm256_shuffle_epi8(table, y));
        let mask = _mm256_movemask_epi8(hits) as u32;
        if mask != 0 {
            return i + mask.trailing_zeros() as usize;
        }
        if i == last {
            return bytes.len();
        }
        // An overlapping last load repeats only bytes known to be clean.
        i = (i + 32).min(last);
    }
}
