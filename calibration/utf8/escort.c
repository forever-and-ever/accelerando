#include "meter.h"
#include <immintrin.h>

typedef uint64_t reader(const byte *p, size_t n);
extern reader bare_one, bare_one_dual, pad_one, pad_one_dual;
extern reader vec_one, vec_one_dual;

static uint64_t scalar(const byte *p, size_t n) {
  uint64_t value = 0;
  for (size_t i = 0; i < n; i += 8) {
    uint64_t word;
    memcpy(&word, p + i, 8);
    value ^= word;
  }
  return value;
}

static inline __attribute__((always_inline)) uint64_t stripe(const byte *p,
                                                             size_t n,
                                                             unsigned strips) {
  size_t span = n / strips / 64 * 64;
  __m256i a[16] = {0};
  for (size_t i = 0; i < span; i += 64)
    for (unsigned j = 0; j < strips; ++j) {
      const byte *u = p + i + span * j;
      __m256i lo = _mm256_loadu_si256((const __m256i_u *)u);
      __m256i hi = _mm256_loadu_si256((const __m256i_u *)(u + 32));
      a[j] = _mm256_xor_si256(a[j], _mm256_xor_si256(lo, hi));
    }
  for (unsigned j = 1; j < strips; ++j)
    a[0] = _mm256_xor_si256(a[0], a[j]);
  return scalar((const byte *)&a[0], 32) ^
         scalar(p + span * strips, n - span * strips);
}

#define STRIPS(nstrip)                                                         \
  static uint64_t plain##nstrip(const byte *p, size_t n) {                     \
    return stripe(p, n, nstrip);                                               \
  }
STRIPS(1)
STRIPS(2)
STRIPS(4)
STRIPS(8)
STRIPS(16)

static const struct arm {
  const char *name;
  reader *read;
  bool dual;
} arms[] = {{"bare", bare_one, false},    {"pad", pad_one, false},
            {"vector", vec_one, false},   {"bare2", bare_one_dual, true},
            {"pad2", pad_one_dual, true}, {"vector2", vec_one_dual, true},
            {"s1", plain1, false},        {"s2", plain2, false},
            {"s4", plain4, false},        {"s8", plain8, false},
            {"s16", plain16, false}};

static void test(struct meter m, size_t n, bool huge) {
  size_t block = 2 << 20;
  byte *p = arena((n + block - 1) / block * block, huge);
  for (size_t i = 0; i < n; i += 8) {
    uint64_t word = (uint64_t)roll() << 32 | roll();
    memcpy(p + i, &word, 8);
  }
  const uint64_t expected = scalar(p, n);
  const uint64_t twice = (n / 64) % 2 == 0 ? scalar(p + (n - 3584) / 2, 64) : 0;
  size_t backing = huge_kib(p);
  enum { count = sizeof arms / sizeof arms[0] };
  for (unsigned round = 0; round < 15; ++round) {
    unsigned order[count];
    shuffle(order, count);
    for (unsigned j = 0; j < count; ++j) {
      struct arm a = arms[order[j]];
      struct totals left = read_meter(m);
      uint64_t begin = now();
      uint64_t x = a.read(p, n);
      uint64_t end = now();
      struct totals right = read_meter(m);
      require(x == (a.dual ? expected ^ twice : expected), "bad reduction");
      printf("%d\t%d\t%zu\t%u\t%s\t%zu", m.cpu, huge, backing, round, a.name,
             n / 64);
      report(left, right, end - begin);
    }
  }
  free(p);
}

int main(void) {
  struct meter m = open_meter();
  puts("cpu\tlarge\thuge_kib\tround\tarm\tlines\tcycles\tinstructions\tns");
  size_t sizes[] = {256 << 10, (80 << 20) + 7168, 96 << 20, (96 << 20) + 3584};
  for (unsigned i = 0; i < sizeof sizes / sizeof sizes[0]; ++i) {
    test(m, sizes[i], i % 2 == 0);
    test(m, sizes[i], i % 2 != 0);
  }
  close_meter(m);
}
