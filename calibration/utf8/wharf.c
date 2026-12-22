#include "meter.h"
#include <immintrin.h>

typedef uint64_t reader(const byte *p, size_t n);
extern reader accelerando_utf8, blind, near8, far40;

static inline __m256i line(const byte *p) {
  return _mm256_xor_si256(_mm256_loadu_si256((const __m256i_u *)p),
                          _mm256_loadu_si256((const __m256i_u *)(p + 32)));
}

static inline uint64_t fold(__m256i v) {
  uint64_t words[4];
  memcpy(words, &v, 32);
  return words[0] ^ words[1] ^ words[2] ^ words[3];
}

static inline __attribute__((always_inline)) uint64_t stripe(const byte *p,
                                                             size_t n,
                                                             unsigned k,
                                                             unsigned lead) {
  const size_t len = n / k;
  __m256i a[16] = {0};
  for (size_t i = 0; i < len; i += 64)
    for (unsigned j = 0; j < k; ++j) {
      const byte *u = p + j * len + i;
      if (lead)
        _mm_prefetch(u + (len - i > 64 * lead ? 64 * lead : 0), _MM_HINT_T0);
      a[j] = _mm256_xor_si256(a[j], line(u));
    }
  for (unsigned j = 1; j < k; ++j)
    a[0] = _mm256_xor_si256(a[0], a[j]);
  return fold(a[0]);
}

static inline __attribute__((always_inline)) uint64_t ahead(const byte *p,
                                                            size_t n,
                                                            unsigned count) {
  __m256i x = _mm256_setzero_si256();
  for (size_t i = 0; i < n; i += 4096) {
    if (n - i > 4096)
      for (unsigned j = 0; j < count; ++j)
        _mm_prefetch(p + i + 4096 + 64 * j, _MM_HINT_T0);
    for (size_t j = 0; j < 4096; j += 64)
      x = _mm256_xor_si256(x, line(p + i + j));
  }
  return fold(x);
}

#define S(k, l)                                                                \
  static uint64_t s##k##_##l(const byte *p, size_t n) {                        \
    return stripe(p, n, k, l);                                                 \
  }
S(1, 0)
S(4, 0)
S(16, 0)
S(1, 24)
#define P(k)                                                                   \
  static uint64_t page##k(const byte *p, size_t n) { return ahead(p, n, k); }
P(0)
P(1)
P(2)
P(4)
P(8)
P(24)

static void test(struct meter m, size_t n, bool large) {
  byte *p = arena(n, large);
  uint64_t all = 0;
  for (size_t i = 0; i < n; i += 8) {
    uint64_t x = (uint64_t)roll() << 32 | roll();
    x &= UINT64_C(0x7f7f7f7f7f7f7f7f);
    memcpy(p + i, &x, 8);
    all ^= x;
  }

  const size_t kib = huge_kib(p);
  const struct {
    const char *name;
    reader *run;
    uint64_t expected;
  } arms[] = {{"certified", accelerando_utf8, 1},
              {"blind", blind, 1},
              {"near8", near8, 1},
              {"far40", far40, 1},
              {"one", s1_0, all},
              {"four", s4_0, all},
              {"sixteen", s16_0, all},
              {"lead24", s1_24, all},
              {"page0", page0, all},
              {"page1", page1, all},
              {"page2", page2, all},
              {"page4", page4, all},
              {"page8", page8, all},
              {"page24", page24, all}};
  enum { count = sizeof arms / sizeof arms[0] };
  // All four comparison functions must catch a damaged last byte.
  byte last = p[n - 1];
  p[n - 1] = 255;
  for (unsigned i = 0; i < 4; ++i)
    require(!arms[i].run(p, n), "accepted damaged text");
  p[n - 1] = last;
  unsigned order[count];
  for (unsigned r = 0; r < 15; ++r) {
    shuffle(order, count);
    for (unsigned j = 0; j < count; ++j) {
      unsigned k = order[j];
      struct totals a = read_meter(m);
      uint64_t begin = now();
      uint64_t result = arms[k].run(p, n);
      uint64_t end = now();
      struct totals b = read_meter(m);
      require(result == arms[k].expected, "bad output");
      printf("%d\t%d\t%zu\t%u\t%s\t%zu", m.cpu, large, kib, r, arms[k].name,
             n / 64);
      report(a, b, end - begin);
    }
  }
  free(p);
}

int main(void) {
  struct meter m = open_meter();
  puts("cpu\tlarge\thuge_kib\tround\tarm\tlines\tcycles\tinstructions\tns");
  const unsigned mib[] = {128, 96, 192};
  for (unsigned i = 0; i < sizeof mib / sizeof mib[0]; ++i) {
    test(m, (size_t)mib[i] << 20, i % 2 == 0);
    test(m, (size_t)mib[i] << 20, i % 2 != 0);
  }
  close_meter(m);
}
