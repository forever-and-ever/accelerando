#include "counter.c"
#include "scan.inc"

#define ARM(name, streams, lead)                                               \
  uint64_t name(const byte *p, size_t n) {                                     \
    return scan(p, n, streams, lead, false);                                   \
  }

ARM(one, 1, 0)
ARM(two, 2, 0)
ARM(four, 4, 0)
ARM(eight, 8, 0)
ARM(look, 1, 32)

// Independent accumulators, one forward address stream.
uint64_t linear(const byte *p, size_t n) {
  __m256i a[8] = {0};
  for (size_t i = 0; i < n; i += 256)
    for (size_t j = 0; j < 8; ++j)
      a[j] = _mm256_xor_si256(a[j], word(p + i + 32 * j));
  for (size_t j = 1; j < 8; ++j)
    a[0] = _mm256_xor_si256(a[0], a[j]);
  return fold(a[0]);
}
