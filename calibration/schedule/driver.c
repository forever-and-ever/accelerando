/* Static, single-vCPU Linux worker. The case table and loops are generated together. */
typedef unsigned char byte;
typedef unsigned long u64;
typedef void loop(byte *, const byte *, const byte *, u64);
#define CASE(name, groups, retired) extern loop name;
#define CELL(label, fn, groups, retired, d, l, r) extern loop fn;
#include "cases.h"
#undef CASE
#undef CELL
static const struct {
  const char *name;
  loop *run;
  unsigned groups;
  unsigned retired;
#ifdef GRID
  unsigned dst, left, right;
#endif
} suite[] = {
#define CASE(name, groups, retired) {#name, name, groups, retired},
#define CELL(label, fn, groups, retired, d, l, r) {#label, fn, groups, retired, d, l, r},
#include "cases.h"
#undef CASE
#undef CELL
};

enum { count = sizeof suite / sizeof *suite, rounds = 27, trips = 32768 };
static _Alignas(4096) byte a[4096], b[4096], out[4096];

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

#ifdef OUTPUT
#include "verify.h"
#endif

asm(".text\n.global _start\n_start:\n b begin");
_Noreturn void begin(void) {
  static struct {
    u64 cycles, instructions, ns, enabled, running;
  } samples[rounds][count];
  singleton();
  for (unsigned i = 0; i < sizeof a; ++i) {
    a[i] = 173 * i + 1;
    b[i] = 61 * i - 7;
    out[i] = 0xa5;
  }
#ifdef OUTPUT
  verify();
#endif
  long fd = event(0, -1);
  event(1, fd);
  for (unsigned j = 0; j < rounds; ++j) {
    for (unsigned k = 0; k < count; ++k) {
      unsigned i = (k + j) % count;
      loop *f = suite[i].run;
#ifdef GRID
      byte *dst = out + suite[i].dst;
      const byte *left = a + suite[i].left, *right = b + suite[i].right;
#else
      byte *dst = out + 448;
      const byte *left = a + 64, *right = b + 192;
#endif
      f(dst, left, right, 512);
      u64 t = now();
      struct counts x = read_group(fd);
      f(dst, left, right, trips);
      struct counts y = read_group(fd);
      samples[j][i].ns = now() - t;
      samples[j][i].cycles = y.cycles - x.cycles;
      samples[j][i].instructions = y.insns - x.insns;
      samples[j][i].enabled = y.enabled - x.enabled;
      samples[j][i].running = y.running - x.running;
    }
  }
  singleton();
  print("round\tvariant\tgroups\tcycles\tinstructions\tns\tenabled\trunning\n");
  for (unsigned j = 0; j < rounds; ++j)
    for (unsigned i = 0; i < count; ++i) {
      field(j, '\t');
      print(suite[i].name);
      print("\t");
      field(trips * suite[i].groups, '\t');
      field(samples[j][i].cycles, '\t');
      field(samples[j][i].instructions, '\t');
      field(samples[j][i].ns, '\t');
      field(samples[j][i].enabled, '\t');
      field(samples[j][i].running, '\n');
    }
  quit(0);
}
