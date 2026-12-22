#include "gears.c"

// Exercise the exact executable used for measurement, with counters off.
static void compare(const byte *p, size_t n, unsigned valid) {
  for (unsigned i = 1; i < width; ++i)
    require(sweep[i].read(p, n) == valid, sweep[i].name);
}

static void __attribute__((constructor)) check(void) {
  __builtin_cpu_init();
  require(__builtin_cpu_supports("avx2"), "AVX2");
  byte field[65536 + 64] = {0};
  for (size_t n = 32767; n <= 33024; ++n) {
    byte *p = field + n % 64;
    size_t seam = n - 3584 - 64 * ((n - 3521) / 128);
    size_t edges[] = {64, seam, n - 3584, n - 64};
    for (size_t cut = 0; cut < sizeof edges / sizeof *edges; ++cut) {
      for (unsigned k = 1; k <= 3; ++k) {
        byte *s = p + edges[cut] - k;
        memcpy(s, "\xf0\x90\x80\x80", 4);
        compare(p, n, 1);
        s[1] = 0x8f;
        compare(p, n, 0);
        memset(s, 0, 4);
      }
    }
  }
  for (size_t i = 0; i < 65536; i += 64) {
    field[i] = 255;
    compare(field, 65536, 0);
    field[i] = 0;
  }
}
