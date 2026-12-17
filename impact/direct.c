/* Direct call cost, independent of the Rust serializer and its closure dispatch. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

typedef unsigned char scan(const unsigned char *);
extern scan eight, fold16, fold32;
static scan *const scans[] = {eight, fold16, fold32};
static _Alignas(4096) unsigned char data[4096 + 16];

static uint64_t cycles(int fd) {
    uint64_t count;
    if (read(fd, &count, sizeof count) != sizeof count) abort();
    return count;
}

static uint64_t ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(void) {
    const struct perf_event_attr attr = {
        .type = PERF_TYPE_HARDWARE, .size = sizeof attr,
        .config = PERF_COUNT_HW_CPU_CYCLES,
        .exclude_kernel = 1, .exclude_hv = 1, .pinned = 1,
    };
    int fd = (int)syscall(__NR_perf_event_open, &attr, 0, -1, -1, 0);
    if (fd < 0) {
        perror("perf_event_open");
        return 1;
    }
    const int cpu = sched_getcpu();
    enum { calls = 10000 };
    puts("case\tbytes\tround\tarm\tcalls\tcycles\tns");
    for (unsigned offset = 0; offset <= 16; offset += 16) {
        unsigned char *page = data + offset;
        for (unsigned i = 0; i < 4096; ++i) page[i] = i & 127;
        for (unsigned round = 0; round < 18; ++round) {
            for (unsigned slot = 0; slot < 3; ++slot) {
                unsigned arm = (round + (round % 2 ? 2 : 1) * slot) % 3;
                scan *f = scans[arm];
                for (unsigned i = 0; i < 500; ++i)
                    if (!f(page)) abort();
                uint64_t c = cycles(fd), t = ns();
                for (unsigned i = 0; i < calls; ++i) f(page);
                uint64_t elapsed = ns() - t, count = cycles(fd) - c;
                if (cpu < 0 || sched_getcpu() != cpu || !count) abort();
                printf("ascii-%u\t4096\t%u\t%u\t%u\t%lu\t%lu\n",
                       offset, round, arm, calls, count, elapsed);
            }
        }
    }
    return close(fd);
}
