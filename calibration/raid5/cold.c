#define _GNU_SOURCE
#include <asm/unistd.h>
#include <linux/perf_event.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

enum { N = 4096, stripe = 5 * N, most = 16384, rounds = 9 };
typedef unsigned char byte;
typedef void kernel(byte *, const byte *, const byte *, const byte *,
                    const byte *);
extern kernel rebuild, indexed, tree, narrow, scalar64;
static const struct {
  const char *name;
  kernel *call;
} cases[] = {{"rebuild", rebuild},
             {"indexed", indexed},
             {"tree", tree},
             {"narrow", narrow},
             {"scalar64", scalar64}};
enum { count = sizeof(cases) / sizeof(*cases) };
/* Stripes resident at once: L1, L2, L2, L3, L3, DRAM. */
static const size_t sizes[] = {1, 8, 16, 128, 512, most};

static uint64_t cycles(int fd) {
  uint64_t t;
  if (read(fd, &t, sizeof t) != sizeof t)
    exit(1);
  return t;
}

static void sweep(kernel *f, byte *base, size_t stripes, size_t sweeps) {
  for (size_t j = 0; j < sweeps; ++j)
    for (size_t i = 0; i < stripes; ++i) {
      byte *p = base + i * stripe;
      f(p + 4 * N, p, p + N, p + 2 * N, p + 3 * N);
    }
}

int main(void) {
  const size_t huge = 2u << 20, len = (size_t)most * stripe;
  byte *raw = mmap(NULL, len + huge, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (raw == MAP_FAILED)
    return 1;
  byte *base = (byte *)(((uintptr_t)raw + huge - 1) & ~(huge - 1));
  madvise(base, len, MADV_HUGEPAGE);
  uint64_t x = 88172645463325252ull;
  for (size_t i = 0; i < len; i += 8) {
    x ^= x << 13, x ^= x >> 7, x ^= x << 17;
    *(uint64_t *)(base + i) = x;
  }
  struct perf_event_attr attr = {.type = PERF_TYPE_HARDWARE,
                                 .size = sizeof attr,
                                 .config = PERF_COUNT_HW_CPU_CYCLES,
                                 .exclude_kernel = 1,
                                 .exclude_hv = 1,
                                 .pinned = 1};
  int fd = (int)syscall(__NR_perf_event_open, &attr, 0, -1, -1, 0);
  if (fd < 0)
    return 1;
  printf("stripes\tvariant\tcalls\tcycles\n");
  for (size_t s = 0; s < sizeof sizes / sizeof *sizes; ++s)
    for (unsigned j = 0; j < rounds; ++j)
      for (unsigned slot = 0; slot < count; ++slot) {
        unsigned k = (slot + j) % count;
        size_t sweeps = most / sizes[s];
        sweep(cases[k].call, base, sizes[s], sweeps > 64 ? 64 : sweeps);
        uint64_t begin = cycles(fd);
        sweep(cases[k].call, base, sizes[s], sweeps);
        uint64_t end = cycles(fd);
        printf("%zu\t%s\t%d\t%lu\n", sizes[s], cases[k].name, most,
               (unsigned long)(end - begin));
      }
}
