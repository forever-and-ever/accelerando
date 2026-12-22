/* Freestanding Linux AArch64, one pinned thread. */
typedef unsigned char byte;
typedef unsigned long u64;

static long invoke(long nr, long a0, long a1, long a2, long a3, long a4) {
  register long x8 asm("x8") = nr;
  register long x0 asm("x0") = a0;
  register long x1 asm("x1") = a1;
  register long x2 asm("x2") = a2;
  register long x3 asm("x3") = a3;
  register long x4 asm("x4") = a4;
  asm volatile("svc #0" : "+r"(x0)
               : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4)
               : "memory", "cc");
  return x0;
}

static _Noreturn void quit(int code) {
  invoke(94, code, 0, 0, 0, 0);
  __builtin_unreachable();
}

static void print(const char *s) {
  long n = 0;
  while (s[n])
    ++n;
  if (invoke(64, 1, (long)s, n, 0, 0) != n)
    quit(2);
}

static void field(u64 x, char end) {
  char buf[24], *p = buf + sizeof buf;
  *--p = 0;
  *--p = end;
  do {
    *--p = '0' + x % 10;
    x /= 10;
  } while (x);
  print(p);
}

static void singleton(void) {
  unsigned cpu;
  u64 mask[128];
  long bytes = invoke(123, 0, sizeof mask, (long)mask, 0, 0);
  if (bytes <= 0 || bytes % 8 || invoke(168, (long)&cpu, 0, 0, 0, 0) || cpu >= bytes * 8)
    quit(3);
  for (unsigned i = 0; i < (unsigned)bytes / sizeof *mask; ++i)
    if (mask[i] != (i == cpu / 64 ? 1ul << (cpu % 64) : 0))
      quit(4);
}

static u64 now(void) {
  struct {
    u64 sec, ns;
  } t;
  if (invoke(113, 4, (long)&t, 0, 0, 0)) /* CLOCK_MONOTONIC_RAW */
    quit(5);
  return t.sec * 1000000000 + t.ns;
}

struct counts {
  u64 members, enabled, running, cycles, insns;
};

static long event(unsigned id, long leader) {
  const struct { /* perf_event_attr v0 */
    unsigned type, size;
    u64 config, period, sample, format, flags, wakeup, address;
  } attr = {
      .size = sizeof attr,
      .config = id,
      .format = 11, /* group, time enabled and running */
      .flags = ((leader < 0) << 2) | (1 << 5) | (1 << 6), /* pinned, no kernel or HV */
  };
  _Static_assert(sizeof attr == 64, "perf ABI");
  long fd = invoke(241, (long)&attr, 0, -1, leader, 0);
  if (fd < 0) {
    print("perf_errno\t");
    field(-fd, '\n');
    quit(6);
  }
  return fd;
}

static struct counts read_group(long fd) {
  struct counts c;
  if (invoke(63, fd, (long)&c, sizeof c, 0, 0) != sizeof c || c.members != 2)
    quit(7);
  return c;
}
