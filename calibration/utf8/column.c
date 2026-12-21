#include "counter.c"
#include <immintrin.h>

void advise(byte *p, size_t n, bool large) {
  require(!madvise(p, n, large ? MADV_HUGEPAGE : MADV_NOHUGEPAGE),
          "page advice");
}

uint64_t sentinel(const byte *p, size_t n) {
  __m256i x[4] = {0};
  size_t span = n / 4;
  for (size_t i = 0; i < span; i += 64) {
    for (unsigned j = 0; j < 4; ++j) {
      const byte *u = p + span * j + i;
      __m256i lo = _mm256_loadu_si256((const __m256i_u *)u);
      __m256i hi = _mm256_loadu_si256((const __m256i_u *)(u + 32));
      x[j] = _mm256_xor_si256(x[j], _mm256_xor_si256(lo, hi));
    }
  }
  __m256i sum = _mm256_xor_si256(_mm256_xor_si256(x[0], x[1]),
                                 _mm256_xor_si256(x[2], x[3]));
  uint64_t words[4];
  memcpy(words, &sum, sizeof words);
  return words[0] ^ words[1] ^ words[2] ^ words[3];
}
