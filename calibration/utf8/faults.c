#include "meter.h"

extern uint64_t accelerando_utf8_brake(const byte *, size_t);

static void survey(struct meter m, size_t q) {
  size_t n = 64 * q;
  size_t bytes = (n + (2UL << 20) - 1) & -(2UL << 20);
  byte *p = arena(bytes, false);
  memset(p, 0, bytes);
  size_t kib = huge_kib(p);
  const size_t seam = q - 56 - (q - 56) / 2;
  const size_t positions[] = {
      q, 0, 1, q / 4, seam - 1, seam, 3 * q / 4, q - 56, q - 1,
  };
  enum { count = sizeof positions / sizeof *positions, calls = 8 };
  for (unsigned r = 0; r < 21; ++r) {
    unsigned order[count];
    shuffle(order, count);
    for (unsigned i = 0; i < count; ++i) {
      size_t j = positions[order[i]];
      if (j < q)
        p[j * 64] = 0xff;
      uint64_t sum = 0;
      struct totals start = read_meter(m);
      uint64_t begin = now();
      for (unsigned repeat = 0; repeat < calls; ++repeat)
        sum += accelerando_utf8_brake(p, n);
      uint64_t end = now();
      struct totals stop = read_meter(m);
      require(sum == (j == q ? calls : 0), "fault classification");
      printf("%d\t0\t%zu\t%u\t%zu\t%zu", m.cpu, kib, r, j, q);
      report(start, stop, end - begin);
      if (j < q)
        p[j * 64] = 0;
    }
  }
  free(p);
}

int main(void) {
  require(__builtin_cpu_supports("avx2"), "requires AVX2");
  struct meter m = open_meter();
  puts("cpu\tlarge\thuge_kib\tround\tarm\tlines\tcycles\tinstructions\tns");
  for (size_t add = 0; add < 2; ++add) {
    survey(m, 4096 + add);
    survey(m, (80UL << 14) + add);
  }
  close_meter(m);
}
