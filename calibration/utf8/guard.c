#define _GNU_SOURCE
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>

typedef void check(const uint8_t *, size_t);

// Place either edge against a hole. The only readable pages are immutable.
void guarded(check *probe) {
  long page = sysconf(_SC_PAGESIZE);
  assert(page >= 4096);
  const size_t n = (size_t)page * 18;
  uint8_t *map =
      mmap(NULL, n + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(map != MAP_FAILED);
  uint8_t *p = map + page;
  assert(!mprotect(p, n, PROT_READ | PROT_WRITE));
  const uint8_t text[] = {'A',  0xc2, 0xa2, 0xe2, 0x82,
                          0xac, 0xf0, 0x90, 0x80, 0x80};
  for (size_t i = 0; i < n; ++i)
    p[i] = text[i % sizeof text];
  assert(!mprotect(p, n, PROT_READ));
  for (size_t i = 0; i <= 8192; ++i) {
    probe(p, i);
    probe(p + (n - i), i);
  }
  for (size_t i = 0; i < 512; ++i) {
    const size_t len = 32767 + i;
    probe(p, len);
    probe(p + n - len, len);
    probe(p + i, 65536);
  }
  assert(!munmap(map, n + 2 * page));
}
