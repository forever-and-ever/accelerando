#define _GNU_SOURCE
#include <asm/unistd.h>
#include <linux/perf_event.h>
#include "rebuild.h"
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum { N = 4096, rounds = 27, reps = 10000 };
typedef unsigned char byte;
typedef void kernel(byte *, const byte *, const byte *, const byte *,
                    const byte *);
static _Alignas(N) byte pages[5][N];

#define X(name) extern kernel name;
#include "cases.h"
#undef X

static const struct {
  const char *name;
  kernel *call;
} cases[] = {
#define X(name) {#name, name},
#include "cases.h"
#undef X
};
enum { count = sizeof(cases) / sizeof(*cases) };

static void verify(void) {
  _Alignas(N) byte original[4][N];
  for (unsigned trial = 0; trial < 64; ++trial) {
    for (unsigned j = 0; j < 4; ++j)
      for (unsigned i = 0; i < N; ++i)
        original[j][i] = (byte)(trial == 0 ? 0 : trial == 1 ? 255 : rand());
    memcpy(pages, original, sizeof original);
    for (unsigned k = 0; k < count; ++k) {
      memset(pages[4], 0xa5, N);
      cases[k].call(pages[4], pages[0], pages[1], pages[2], pages[3]);
      if (memcmp(original, pages, sizeof original) != 0)
        abort();
      for (unsigned i = 0; i < N; ++i) {
        if (pages[4][i] != (original[0][i] ^ original[1][i] ^ original[2][i] ^
                            original[3][i])) {
          fprintf(stderr, "%s failed at byte %u\n", cases[k].name, i);
          exit(1);
        }
      }
    }
  }
}

static uint64_t cycles(int fd) {
  uint64_t t;
  if (read(fd, &t, sizeof t) != sizeof t) {
    perror("cycles");
    exit(1);
  }
  return t;
}

static void batch(kernel *f, unsigned n) {
  for (unsigned j = 0; j < n; ++j)
    f(pages[4], pages[0], pages[1], pages[2], pages[3]);
}

int main(int argc, char **argv) {
  if (!__builtin_cpu_supports("avx2")) {
    fputs("AVX2 required for differential execution\n", stderr);
    return 1;
  }
  verify();
  if (argc == 1)
    return 0;
  if (argc != 2 || strcmp(argv[1], "measure"))
    return 2;
  struct perf_event_attr attr = {.type = PERF_TYPE_HARDWARE,
                                 .size = sizeof attr,
                                 .config = PERF_COUNT_HW_CPU_CYCLES,
                                 .exclude_kernel = 1,
                                 .exclude_hv = 1,
                                 .pinned = 1};
  int fd = (int)syscall(__NR_perf_event_open, &attr, 0, -1, -1, 0);
  if (fd < 0) {
    perror("perf_event_open");
    return 1;
  }
  const int cpu = sched_getcpu();
  uint64_t samples[rounds][count];
  for (unsigned j = 0; j < rounds; ++j) {
    for (unsigned slot = 0; slot < count; ++slot) {
      unsigned k = (slot + j) % count;
      kernel *f = cases[k].call;
      batch(f, 500);
      uint64_t begin = cycles(fd);
      batch(f, reps);
      uint64_t end = cycles(fd);
      if (cpu < 0 || sched_getcpu() != cpu || end <= begin)
        abort();
      samples[j][k] = end - begin;
    }
  }
  close(fd);
  printf("round\tvariant\tcalls\tcycles\n");
  for (unsigned j = 0; j < rounds; ++j)
    for (unsigned k = 0; k < count; ++k)
      printf("%u\t%s\t%d\t%lu\n", j, cases[k].name, reps,
             (unsigned long)samples[j][k]);
}
