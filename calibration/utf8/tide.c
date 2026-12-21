#include "meter.h"
#include <immintrin.h>

typedef uint64_t reader(const byte *, size_t);
extern reader accelerando_utf8, accelerando_utf8_dual, shifted_dual;

static inline __m256i line(const byte *p) {
  return _mm256_xor_si256(_mm256_loadu_si256((const __m256i_u *)p),
                          _mm256_loadu_si256((const __m256i_u *)(p + 32)));
}

static inline uint64_t fold(__m256i v) {
  uint64_t w[4];
  memcpy(w, &v, sizeof w);
  return w[0] ^ w[1] ^ w[2] ^ w[3];
}

static uint64_t four(const byte *p, size_t n) {
  __m256i a[4] = {0};
  for (size_t i = 0; i < n / 4; i += 64)
    for (unsigned j = 0; j < 4; ++j)
      a[j] = _mm256_xor_si256(a[j], line(p + i + j * (n / 4)));
  return fold(a[0]) ^ fold(a[1]) ^ fold(a[2]) ^ fold(a[3]);
}

// Multiply a contiguous field of the offset by an odd constant modulo
// its field size. Keep all four address laws in the same instruction body.
static inline size_t permute(size_t i, size_t mask) {
  return (i & ~mask) | (((i & mask) * 157) & mask);
}

__attribute__((noipa)) static uint64_t walk(const byte *p, size_t n,
                                            size_t mask, bool hint, bool pad) {
  size_t span = n / 2;
  const byte *q = p + span;
  __m256i x = _mm256_setzero_si256(), y = x;
  for (size_t i = 0; i < span; i += 64) {
    if (hint) {
      size_t h = permute((i + 28 * 64) & (span - 1), mask);
      _mm_prefetch(p + h, _MM_HINT_T0);
      _mm_prefetch(q + h, _MM_HINT_T0);
    }
    if (pad)
      __asm__ volatile(".rept 32\nnop\n.endr" ::: "memory");
    size_t j = permute(i, mask);
    x = _mm256_xor_si256(x, line(p + j));
    y = _mm256_xor_si256(y, line(q + j));
  }
  return fold(_mm256_xor_si256(x, y));
}

struct arm {
  const char *name;
  reader *run;
  size_t mask;
  bool hint, pad;
};

static const struct arm offsets[] = {
    {.name = "old", .run = accelerando_utf8},
    {.name = "standard", .run = accelerando_utf8_dual},
    {.name = "shifted", .run = shifted_dual},
    {.name = "four", .run = four},
};
#define LAW(name, bits)                                                        \
  {name, NULL, bits, false, false}, {name "+t", NULL, bits, true, false},      \
      {name "+p", NULL, bits, false, true}, {                                  \
    name "+tp", NULL, bits, true, true                                         \
  }
static const struct arm laws[] = {
    LAW("linear", 0),
    LAW("line", 63 * 64),
    LAW("page", 511 * 4096),
    LAW("both", (2 << 20) - 64),
    {.name = "four", .run = four},
};

static void test(struct meter m, bool large, size_t bytes, bool service) {
  const struct arm *arms = service ? laws : offsets;
  unsigned count =
      (service ? sizeof laws : sizeof offsets) / sizeof(struct arm);
  size_t alloc = bytes + (service ? 0 : (2 << 20));
  byte *p = arena(alloc, large);
  for (size_t i = 0; i < alloc; i += 8) {
    uint64_t x = (uint64_t)roll() << 32 | roll();
    x &= UINT64_C(0x7f7f7f7f7f7f7f7f);
    memcpy(p + i, &x, 8);
  }
  const size_t kib = huge_kib(p);
  const unsigned cells = !service && bytes == (64U << 20) ? 16 : 1;
  unsigned sizes[16];
  shuffle(sizes, cells);
  for (unsigned i = 0; i < cells; ++i) {
    size_t n = bytes + (service ? 0 : cells == 1 ? 3584 : 512 * sizes[i]);
    if (!service) {
      byte save = p[n - 1];
      p[n - 1] = 255;
      for (unsigned j = 0; j < count - 1; ++j)
        require(!arms[j].run(p, n), "accepted bad tail");
      p[n - 1] = save;
    }
    uint64_t sum = 0;
    for (size_t k = 0; k < n; k += 8) {
      uint64_t word;
      memcpy(&word, p + k, 8);
      sum ^= word;
    }
    for (unsigned r = 0; r < 15; ++r) {
      unsigned order[sizeof laws / sizeof laws[0]];
      shuffle(order, count);
      for (unsigned j = 0; j < count; ++j) {
        struct arm a = arms[order[j]];
        struct totals start = read_meter(m);
        uint64_t begin = now();
        uint64_t got = a.run ? a.run(p, n) : walk(p, n, a.mask, a.hint, a.pad);
        uint64_t end = now();
        struct totals stop = read_meter(m);
        require(got == (service || a.run == four ? sum : 1), "wrong answer");
        printf("%d\t%d\t%zu\t%u\t%s\t%zu", m.cpu, large, kib, r, a.name,
               n / 64);
        report(start, stop, end - begin);
      }
    }
  }
  free(p);
}

int main(void) {
  struct meter m = open_meter();
  puts("cpu\tlarge\thuge_kib\tround\tarm\tlines\tcycles\tinstructions\tns");
  for (unsigned i = 0; i < 4; ++i) {
    const unsigned mib[] = {64, 128, 4, 128};
    test(m, i % 2 == 0, (size_t)mib[i] << 20, i >= 2);
    test(m, i % 2 != 0, (size_t)mib[i] << 20, i >= 2);
  }
  close_meter(m);
}
