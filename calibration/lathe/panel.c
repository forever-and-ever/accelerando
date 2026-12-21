#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

typedef unsigned char byte;
typedef void convert(const void *, unsigned long, void *);
extern void seq(convert *, const void *, const void *, unsigned long, void *, unsigned long);

#define X(name, a, b, sign) extern convert name;
#include "cells.h"
#undef X

struct cell {
    const char *name;
    convert *fn;
    unsigned a, b, sign;
};
static const struct cell cells[] = {
#define X(name, a, b, sign) {#name, name, a, b, sign},
#include "cells.h"
#undef X
};

enum { count = sizeof cells / sizeof *cells, rounds = 27, calls = 4096 };
struct sample {
    unsigned k;
    uint64_t ns, cycles, instructions, enabled, running;
};
static struct sample samples[rounds][count];
static _Alignas(4096) byte input[2][8192], output[8192];

static void check(void) {
    uint32_t state = 0x3616501;
    for (unsigned i = 0; i < sizeof output; i++) {
        state = state * 1664525 + 1013904223;
        input[0][i] = state >> 24;
        input[1][i] = ~input[0][i];
    }
    for (int k = 0; k < count; k++) {
        const struct cell *c = cells + k;
        for (int j = 0; j < 2; j++) {
            c->fn(input[j], sizeof output / c->b, output);
            for (unsigned i = 0; i < sizeof output; i++) {
                const byte *p = input[j] + i / c->b * c->a;
                byte expected = i % c->b < c->a                 ? p[i % c->b]
                                : c->sign && p[c->a - 1] >= 128 ? 255
                                                                : 0;
                if (output[i] != expected) {
                    fprintf(stderr, "%s: byte %u differs\n", c->name, i);
                    exit(5);
                }
            }
        }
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
    if (fd < 0) {
        perror("perf_event_open");
        exit(1);
    }
    return fd;
}

struct group {
    uint64_t nr, enabled, running, cycles, instructions;
};
static struct group read_group(int fd) {
    struct group x;
    if (read(fd, &x, sizeof x) != sizeof x || x.nr != 2)
        exit(7);
    return x;
}

static uint64_t now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts))
        abort();
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

int main(void) {
    int cpu = sched_getcpu();
    cpu_set_t set;
    if (cpu < 0 || sched_getaffinity(0, sizeof set, &set) || CPU_COUNT(&set) != 1)
        return 9;
    check();
    int fd = counter(PERF_COUNT_HW_CPU_CYCLES, -1);
    int ins = counter(PERF_COUNT_HW_INSTRUCTIONS, fd);
    int order[count];
    for (int i = 0; i < count; i++)
        order[i] = i;
    srand(617317);
    for (int r = 0; r < rounds; r++) {
        for (int i = count; i > 1; --i) {
            int j = rand() % i;
            int t = order[j];
            order[j] = order[i - 1];
            order[i - 1] = t;
        }
        for (int i = 0; i < count; i++) {
            int j = order[i];
            convert *fn = cells[j].fn;
            unsigned n = sizeof output / cells[j].b;
            seq(fn, input[0], input[1], n, output, 384);
            struct group a = read_group(fd);
            uint64_t start = now();
            seq(fn, input[0], input[1], n, output, calls);
            uint64_t stop = now();
            struct group b = read_group(fd);
            samples[r][i] = (struct sample){j,
                                            stop - start,
                                            b.cycles - a.cycles,
                                            b.instructions - a.instructions,
                                            b.enabled - a.enabled,
                                            b.running - a.running};
        }
    }
    if (sched_getcpu() != cpu)
        return 6;
    puts("round\tvariant\tcalls\tns\tcycles\tinstructions\tenabled\trunning");
    for (int r = 0; r < rounds; r++) {
        for (int i = 0; i < count; i++) {
            struct sample t = samples[r][i];
            printf("%d\t%s\t%u\t%lu\t%lu\t%lu\t%lu\t%lu\n", r, cells[t.k].name, calls, t.ns,
                   t.cycles, t.instructions, t.enabled, t.running);
        }
    }
    return close(ins) || close(fd);
}
