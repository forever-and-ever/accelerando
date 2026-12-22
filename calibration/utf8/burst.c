#include "meter.h"
#include <immintrin.h>

enum { bytes = 128U << 20, width = 64, rounds = 101 };

static uint64_t reduce(const byte *const *address, unsigned q) {
  __m256i a = _mm256_setzero_si256(), b = a;
  for (unsigned i = 0; i < q; ++i) {
    const byte *p = address[i];
    a = _mm256_xor_si256(a, _mm256_loadu_si256((const __m256i_u *)p));
    b = _mm256_xor_si256(b, _mm256_loadu_si256((const __m256i_u *)(p + 32)));
  }
  uint64_t v[4];
  a = _mm256_xor_si256(a, b);
  memcpy(v, &a, sizeof v);
  return v[0] ^ v[1] ^ v[2] ^ v[3];
}

static void panel(struct meter m, bool large) {
  static const unsigned lengths[] = {0,  1,  2,  4,  8,  12, 15, 16, 17, 20,
                                     24, 28, 31, 32, 33, 40, 48, 49, 56, 64};
  enum { count = sizeof lengths / sizeof lengths[0] };
  byte *p = arena(bytes, large);
  for (size_t k = 0; k < bytes; k += 4) {
    unsigned x = roll();
    memcpy(p + k, &x, 4);
  }
  size_t kib = huge_kib(p);
  unsigned order[2 * count];
  const byte *address[width];
  for (unsigned trial = 0; trial < rounds; ++trial) {
    shuffle(order, 2 * count);
    for (unsigned k = 0; k < 2 * count; ++k) {
      unsigned q = lengths[order[k] % count];
      bool scatter = order[k] >= count;
      const byte *base = p + 4096 * (roll() % (bytes / 4096));
      uint64_t expected = 0;
      for (unsigned i = 0; i < q; ++i) {
        // Each scattered line belongs to its own disjoint 2 MiB slab.
        unsigned index =
            i * (bytes / width / 64) + roll() % (bytes / width / 64);
        const byte *line = scatter ? p + 64 * index : base + 64 * i;
        address[i] = line;
        for (unsigned j = 0; j < 64; j += 8) {
          uint64_t word;
          memcpy(&word, line + j, 8);
          expected ^= word;
        }
      }
      for (unsigned i = 0; i < q; ++i)
        _mm_clflush(address[i]);
      _mm_mfence();
      struct totals a = read_meter(m);
      uint64_t begin = now();
      uint64_t got = reduce(address, q);
      __asm__ volatile("" : : "r"(got) : "memory");
      uint64_t end = now();
      struct totals b = read_meter(m);
      require(got == expected, "bad burst reduction");
      printf("%d\t%d\t%zu\t%u\t%d\t%u", m.cpu, large, kib, trial, scatter, q);
      report(a, b, end - begin);
    }
  }
  free(p);
}

int main(void) {
  puts("cpu\tlarge\thuge_"
       "kib\tround\tscattered\tlines\tcycles\tinstructions\tns");
  struct meter m = open_meter();
  panel(m, true);
  panel(m, false);
  close_meter(m);
}
