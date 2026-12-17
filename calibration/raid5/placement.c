#define _GNU_SOURCE
#include <asm/unistd.h>
#include <linux/perf_event.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

enum { N = 4096, reps = 4000 };
typedef unsigned char byte;
typedef void kernel(byte *, const byte *, const byte *, const byte *,
                    const byte *);
extern kernel rebuild;
static int fd;

static uint64_t cycles(void) {
  uint64_t t;
  if (read(fd, &t, sizeof t) != sizeof t)
    exit(1);
  return t;
}

/* Median cycles per call with the pages at the given addresses. */
static double cost(byte *o, byte *a, byte *b, byte *c, byte *d) {
  byte *all[] = {o, a, b, c, d};
  for (unsigned k = 0; k < 5; ++k)
    memset(all[k], 0x11 * (k + 1), N);
  uint64_t s[5];
  for (unsigned j = 0; j < 5; ++j) {
    for (unsigned k = 0; k < 500; ++k)
      rebuild(o, a, b, c, d);
    uint64_t begin = cycles();
    for (unsigned k = 0; k < reps; ++k)
      rebuild(o, a, b, c, d);
    s[j] = cycles() - begin;
  }
  for (unsigned i = 0; i < 5; ++i)
    for (unsigned j = i + 1; j < 5; ++j)
      if (s[j] < s[i]) {
        uint64_t t = s[i];
        s[i] = s[j], s[j] = t;
      }
  return (double)s[2] / reps;
}

int main(void) {
  struct perf_event_attr attr = {.type = PERF_TYPE_HARDWARE,
                                 .size = sizeof attr,
                                 .config = PERF_COUNT_HW_CPU_CYCLES,
                                 .exclude_kernel = 1,
                                 .exclude_hv = 1,
                                 .pinned = 1};
  fd = (int)syscall(__NR_perf_event_open, &attr, 0, -1, -1, 0);
  const size_t span = (size_t)1 << 28;
  byte *raw = mmap(NULL, 3 * span, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (fd < 0 || raw == MAP_FAILED)
    return 1;
  byte *base = (byte *)(((uintptr_t)raw + span - 1) & ~(span - 1));
#define P(k) (base + (size_t)(k) * N)
#define X(i, j)                                                                \
  ((byte *)((uintptr_t)P(1) ^ ((uintptr_t)1 << (i)) ^ ((uintptr_t)1 << (j))))
  puts("layout\tmedian_cycles");
  printf("contiguous\t%.2f\n", cost(P(5), P(1), P(2), P(3), P(4)));
  printf("input_pair\t%.2f\n", cost(P(5), P(1), X(15, 20), P(3), P(4)));
  printf("four_inputs\t%.2f\n",
         cost(P(5), P(1), X(15, 20), X(16, 21), X(17, 22)));
  printf("output_pair\t%.2f\n", cost(X(18, 23), P(1), P(2), P(3), P(4)));
  printf("all_five\t%.2f\n",
         cost(X(18, 23), P(1), X(15, 20), X(16, 21), X(17, 22)));
  munmap(raw, 3 * span);
  close(fd);
}
