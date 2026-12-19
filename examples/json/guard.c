#define _GNU_SOURCE
#include "scan.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern size_t check_short(size_t, size_t, const uint8_t *, size_t);

static void expect(const uint8_t *s, size_t n, size_t i) {
    assert(accelerando_json_prefix(s, n) == i);
    if (n < 32) assert(check_short(0, 0, s, n) == i);
}

/* Put the same input against either inaccessible neighbor. Sweeping lengths
   changes the start alignment and the overlap of the last load. */
static void check(uint8_t *s, size_t n) {
    memset(s, 0x80, n);
    expect(s, n, n);
    for (size_t i = 0; i < n; ++i) {
        for (unsigned b = 0; b < 256; ++b) {
            s[i] = b;
            size_t stop = b < 32 || b == '"' || b == '\\' ? i : n;
            expect(s, n, stop);
        }
        s[i] = 0x80;
    }
}

int main(int argc, char **argv) {
    int require = argc == 2 && !strcmp(argv[1], "--require");
    if (argc != 1 && !require) return 2;
    if (!__builtin_cpu_supports("avx2")) {
        if (require) return 1;
        puts("no AVX2: skipped native JSON checks");
        return 0;
    }
    int masked = __builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512vl")
        && __builtin_cpu_supports("bmi2");
    if (require && !masked) {
        fputs("timing requires AVX-512BW/VL and BMI2\n", stderr);
        return 1;
    }
    long page = sysconf(_SC_PAGESIZE);
    assert(page >= 128);
    uint8_t *map = mmap(NULL, page * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(map != MAP_FAILED);
    uint8_t *s = map + page;
    assert(mprotect(s, page, PROT_READ | PROT_WRITE) == 0);
    if (masked) expect(map, 0, 0);
    else assert(accelerando_json_prefix(map, 0) == 0);
    for (size_t n = masked ? 1 : 32; n <= 97; ++n) {
        check(s, n);
        check(s + page - n, n);
    }
    memset(s, 'a', page);
    memset(s + page - 9, '"', 9);
    assert(mprotect(s, page, PROT_READ) == 0);
    expect(s, page, (size_t)page - 9);
    if (masked) expect(s + page - 31, 31, 22);
    assert(munmap(map, page * 3) == 0);
    puts(masked ? "JSON function and inline region: both guard pages, every byte and lane, read-only input"
                : "JSON: AVX2 guard pages; inline and 1–31 skipped (need AVX-512BW/VL and BMI2)");
}
