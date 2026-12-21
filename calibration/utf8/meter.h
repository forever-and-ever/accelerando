#ifndef ACCELERANDO_METER_H
#define ACCELERANDO_METER_H

#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <linux/perf_event.h>
#include <sched.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

typedef unsigned char byte;

static void require(bool ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "%s (errno %d)\n", what, errno);
    exit(EXIT_FAILURE);
  }
}

static int counter(int config, int group) {
  struct perf_event_attr attr = {.type = PERF_TYPE_HARDWARE,
                                 .size = sizeof attr,
                                 .config = config,
                                 .pinned = group < 0,
                                 .exclude_kernel = 1,
                                 .exclude_hv = 1,
                                 .read_format = PERF_FORMAT_GROUP |
                                                PERF_FORMAT_TOTAL_TIME_ENABLED |
                                                PERF_FORMAT_TOTAL_TIME_RUNNING};
  int fd = syscall(SYS_perf_event_open, &attr, 0, -1, group, 0);
  require(fd >= 0, "perf_event_open");
  return fd;
}

struct meter {
  int cycles, instructions, cpu;
};
struct totals {
  uint64_t nr, enabled, running, cycles, instructions;
};

static struct meter open_meter(void) {
  cpu_set_t set;
  int cpu = sched_getcpu();
  require(cpu >= 0 && !sched_getaffinity(0, sizeof set, &set) &&
              CPU_COUNT(&set) == 1,
          "requires a single assigned CPU");
  int leader = counter(PERF_COUNT_HW_CPU_CYCLES, -1);
  return (struct meter){leader, counter(PERF_COUNT_HW_INSTRUCTIONS, leader),
                        cpu};
}

static void close_meter(struct meter m) {
  require(sched_getcpu() == m.cpu, "CPU migrated");
  require(!close(m.instructions) && !close(m.cycles), "close counters");
}

static struct totals read_meter(struct meter m) {
  struct totals t;
  require(read(m.cycles, &t, sizeof t) == sizeof t && t.nr == 2,
          "read counters");
  return t;
}

static uint64_t now(void) {
  struct timespec t;
  require(!clock_gettime(CLOCK_MONOTONIC_RAW, &t), "clock_gettime");
  return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void report(struct totals a, struct totals b, uint64_t ns) {
  require(b.enabled > a.enabled &&
              b.running - a.running == b.enabled - a.enabled,
          "multiplexed counters");
  printf("\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n", b.cycles - a.cycles,
         b.instructions - a.instructions, ns);
}

static unsigned roll(void) {
  static uint64_t seed = 97173821;
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return seed >> 32;
}

static void shuffle(unsigned *order, unsigned n) {
  for (unsigned i = 0; i < n; ++i) {
    unsigned j = roll() % (i + 1);
    order[i] = i == j ? i : order[j];
    order[j] = i;
  }
}

static void *arena(size_t bytes, bool large) {
  const size_t page = 2UL << 20;
  void *p = NULL;
  require(bytes % page == 0 && !posix_memalign(&p, page, bytes),
          "allocate arena");
  require(!madvise(p, bytes, large ? MADV_HUGEPAGE : MADV_NOHUGEPAGE),
          "page advice");
  return p;
}

// Record actual huge-page backing, not just the allocation request.
static size_t huge_kib(const void *p) {
  FILE *maps = fopen("/proc/self/smaps", "r");
  require(maps != NULL, "read mapping sizes");
  bool here = false;
  char buf[512];
  while (fgets(buf, sizeof buf, maps)) {
    uintptr_t a, b;
    if (sscanf(buf, "%" SCNxPTR "-%" SCNxPTR, &a, &b) == 2)
      here = a <= (uintptr_t)p && (uintptr_t)p < b;
    size_t kib;
    if (here && sscanf(buf, "AnonHugePages: %zu kB", &kib) == 1) {
      fclose(maps);
      return kib;
    }
  }
  fclose(maps);
  require(false, "no huge-page count");
  return 0;
}

#endif
