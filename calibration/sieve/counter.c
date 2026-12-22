#include "counters.h"

extern int getpagesize(void);
extern void *mmap(void *, u64, int, int, int, long);
extern int mprotect(void *, u64, int);
extern int munmap(void *, u64);
extern unsigned accelerando_sieve(const byte *, u64);

void check_worker(void) {
  singleton();
  u64 page = getpagesize();
  if (page < 4096)
    quit(20);
  byte *p = mmap(0, page * 3, 0, 0x22, -1, 0);
  if (p == (void *)-1 || mprotect(p + page, page, 3))
    quit(21);
  for (u64 i = 0; i < page; ++i)
    p[page + i] = (byte)(i & 127);
  if (mprotect(p + page, page, 1))
    quit(22);
  for (u64 n = 2816; n < 3008; ++n) {
    if (accelerando_sieve(p + page, n) != 1 ||
        accelerando_sieve(p + 2 * page - n, n) != 1)
      quit(23);
  }
  if (munmap(p, page * 3))
    quit(24);
}

static long group_fd;
static long insn_fd;

void open_counters(void) {
  singleton();
  group_fd = event(0, -1);
  insn_fd = event(1, group_fd);
}

void read_counters(u64 *out) {
  struct counts v = read_group(group_fd);
  out[0] = now();
  out[1] = v.cycles;
  out[2] = v.insns;
  out[3] = v.enabled;
  out[4] = v.running;
}

void close_counters(void) {
  if (invoke(57, insn_fd, 0, 0, 0, 0) || invoke(57, group_fd, 0, 0, 0, 0))
    quit(25);
  singleton();
}
