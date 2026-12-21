#include "meter.h"
#include <immintrin.h>

enum { bytes = 128U << 20, lines = bytes / 64, rounds = 15 };
typedef uint64_t reader(const byte *p, size_t n);

static uint64_t search(const byte *p, size_t n) {
  return memchr(p, 255, n) != NULL;
}

static uint64_t tap(const byte *p, size_t n) {
  uint64_t x = 0;
  for (size_t i = 0; i < n; i += 64) {
    uint64_t word;
    memcpy(&word, p + i, 8);
    x ^= word;
  }
  return x;
}

static inline __m256i word(const byte *p) {
  return _mm256_loadu_si256((const __m256i_u *)p);
}

static inline uint64_t fold(__m256i v) {
  uint64_t a[4];
  memcpy(a, &v, 32);
  return a[0] ^ a[1] ^ a[2] ^ a[3];
}

static inline __attribute__((always_inline)) uint64_t
scan(const byte *p, size_t n, unsigned streams, unsigned lead, bool evict) {
  __m256i acc[8] = {0};
  size_t part = n / streams;
  for (size_t i = 0; i < part; i += 64) {
    for (size_t j = 0; j < streams; ++j) {
      const byte *here = p + j * part + i;
      if (lead) {
        const byte *q = here + (part - i > lead * 64 ? lead * 64 : 0);
        if (evict)
          _mm_prefetch(q, _MM_HINT_NTA);
        else
          _mm_prefetch(q, _MM_HINT_T0);
      }
      acc[j] = _mm256_xor_si256(acc[j],
                                _mm256_xor_si256(word(here), word(here + 32)));
    }
  }
  for (size_t j = 1; j < streams; ++j)
    acc[0] = _mm256_xor_si256(acc[0], acc[j]);
  return fold(acc[0]);
}

#define FULL(X)                                                                \
  X(one, 1, 0, false)                                                          \
  X(two, 2, 0, false) X(four, 4, 0, false) X(eight, 8, 0, false)               \
      X(lead8, 1, 8, false) X(lead16, 1, 16, false) X(lead24, 1, 24, false)    \
          X(lead32, 1, 32, false) X(lead48, 1, 48, false)                      \
              X(lead64, 1, 64, false) X(lead96, 1, 96, false)                  \
                  X(lead128, 1, 128, false) X(dual, 2, 24, false)              \
                      X(quad, 4, 16, false) X(nta, 1, 64, true)
#define FORM(name, k, l, e)                                                    \
  static uint64_t name(const byte *p, size_t n) { return scan(p, n, k, l, e); }
FULL(FORM)
#undef FORM
#define CELL(name, ...) {#name, name},

static void test(struct meter m, bool large) {
  byte *p = arena(bytes, large);
  uint64_t all = 0, wordwise = 0;
  for (size_t i = 0; i < bytes; i += 8) {
    uint64_t x = (uint64_t)roll() << 32 | roll();
    x &= UINT64_C(0x7f7f7f7f7f7f7f7f);
    memcpy(p + i, &x, 8);
    all ^= x;
    if (i % 64 == 0)
      wordwise ^= x;
  }
  const size_t kib = huge_kib(p);
  const struct {
    const char *name;
    reader *fn;
  } arm[] = {CELL(search) CELL(tap) FULL(CELL)};
  enum { count = sizeof arm / sizeof arm[0] };
  unsigned order[count];
  for (unsigned r = 0; r < rounds; ++r) {
    shuffle(order, count);
    for (unsigned j = 0; j < count; ++j) {
      unsigned k = order[j];
      struct totals a = read_meter(m);
      uint64_t begin = now();
      uint64_t result = arm[k].fn(p, bytes);
      uint64_t end = now();
      struct totals b = read_meter(m);
      uint64_t expected = arm[k].fn == search ? 0
                          : arm[k].fn == tap  ? wordwise
                                              : all;
      require(result == expected, "bad reader reduction");
      printf("%d\t%d\t%zu\t%u\t%s\t%u", m.cpu, large, kib, r, arm[k].name,
             lines);
      report(a, b, end - begin);
    }
  }
  free(p);
}

int main(void) {
  struct meter m = open_meter();
  puts("cpu\tlarge\thuge_kib\tround\treader\tlines\tcycles\tinstructions\tns");
  test(m, true);
  test(m, false);
  close_meter(m);
}
