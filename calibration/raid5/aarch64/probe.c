/* Freestanding Linux AArch64: the worker needs no compiler or network. */
#include "rebuild.h"

typedef unsigned char byte;
typedef unsigned long u64;
typedef __typeof__(rebuild) kernel;
#ifndef FLEET
#define FLEET "cases.h"
#endif
#define X(name) extern kernel name;
#include FLEET
#undef X

static const struct {
  const char *name;
  kernel *call;
} cases[] = {
#define X(name) {#name, name},
#include FLEET
#undef X
};
enum {
  count = sizeof(cases) / sizeof(*cases),
  N = 4096,
  rounds = 27,
  reps = 10000
};
static _Alignas(N) byte pages[5][N];

static long syscall5(long nr, long a, long b, long c, long d, long e) {
  register long x8 asm("x8") = nr;
  register long x0 asm("x0") = a;
  register long x1 asm("x1") = b;
  register long x2 asm("x2") = c;
  register long x3 asm("x3") = d;
  register long x4 asm("x4") = e;
  asm volatile("svc #0"
               : "+r"(x0)
               : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4)
               : "memory", "cc");
  return x0;
}

enum {
  sys_read = 63,
  sys_write = 64,
  sys_exit_group = 94,
  sys_getaffinity = 123,
  sys_clock_gettime = 113,
  sys_getcpu = 168,
  sys_perf_event_open = 241
};

static _Noreturn void quit(int code) {
  syscall5(sys_exit_group, code, 0, 0, 0, 0);
  __builtin_unreachable();
}

static void print(const char *text) {
  long len = 0;
  while (text[len])
    ++len;
  if (syscall5(sys_write, 1, (long)text, len, 0, 0) != len)
    quit(2);
}

static void field(u64 n, char separator) {
  char buf[22];
  char *p = buf + sizeof buf;
  *--p = 0;
  *--p = separator;
  do {
    *--p = '0' + n % 10;
    n /= 10;
  } while (n);
  print(p);
}

static void batch(kernel *f, unsigned n) {
  for (unsigned i = 0; i < n; ++i)
    f(pages[4], pages[0], pages[1], pages[2], pages[3]);
}

static void verify(void) {
  static byte original[4][N];
  unsigned seed = 1;
  for (unsigned trial = 0; trial < 64; ++trial) {
    for (unsigned j = 0; j < 4; ++j)
      for (unsigned i = 0; i < N; ++i) {
        seed = 1664525 * seed + 1013904223;
        original[j][i] = pages[j][i] = trial == 0   ? 0
                                       : trial == 1 ? 255
                                                    : seed >> 24;
      }
    for (unsigned k = 0; k < count; ++k) {
      for (unsigned i = 0; i < N; ++i)
        pages[4][i] = trial ^ 0xa5;
      batch(cases[k].call, 1);
      for (unsigned i = 0; i < N; ++i) {
        byte expected = 0;
        for (unsigned j = 0; j < 4; ++j) {
          if (pages[j][i] != original[j][i])
            quit(3);
          expected ^= original[j][i];
        }
        if (pages[4][i] != expected)
          quit(4);
      }
    }
  }
}

static unsigned cpu(void) {
  unsigned id;
  if (syscall5(sys_getcpu, (long)&id, 0, 0, 0, 0))
    quit(5);
  return id;
}

static u64 now(void) {
  struct {
    u64 sec, ns;
  } t;
  enum { monotonic_raw = 4 };
  if (syscall5(sys_clock_gettime, monotonic_raw, (long)&t, 0, 0, 0))
    quit(6);
  return t.sec * 1000000000 + t.ns;
}

static long open_event(unsigned event, long leader) {
  /* Linux perf_event_attr v0. Type/config zero select hardware CPU cycles. */
  const struct {
    unsigned type, size;
    u64 config, period, sample, format, flags, wakeup, bp_addr;
  } attr = {
      .size = sizeof attr,
      .config = event,
#ifdef AUDIT
      .format = 11, /* group, time enabled and running */
#else
      .format = 3,
#endif
      .flags = ((leader < 0) << 2) | (1 << 5) | (1 << 6), /* pin group, exclude kernel and HV */
  };
  _Static_assert(sizeof attr == 64, "perf ABI");
  return syscall5(sys_perf_event_open, (long)&attr, 0, -1, leader, 0);
}

struct counter {
#ifdef AUDIT
  u64 members, enabled, running, value, instructions;
#else
  u64 value, enabled, running;
#endif
};

static struct counter read_cycles(long fd) {
  struct counter c = {0};
  if (fd >= 0 && syscall5(sys_read, fd, (long)&c, sizeof c, 0, 0) != sizeof c)
    quit(7);
#ifdef AUDIT
  if (fd >= 0 && c.members != 2)
    quit(10);
#endif
  return c;
}

static void measure(void) {
  static struct {
    u64 ns, cycles, enabled, running;
#ifdef AUDIT
    u64 instructions;
#endif
  } samples[rounds][count];
  const unsigned id = cpu();
  static u64 mask[128];
  if (syscall5(sys_getaffinity, 0, sizeof mask, (long)mask, 0, 0) < 0 ||
      id >= 8 * sizeof mask)
    quit(8);
  for (unsigned k = 0; k < sizeof mask / sizeof *mask; ++k)
    if (mask[k] != (k == id / 64 ? 1ul << (id % 64) : 0))
      quit(8);
  const long fd = open_event(0, -1);
#ifdef AUDIT
  if (fd >= 0 && open_event(1, fd) < 0)
    quit(11);
#endif
  for (unsigned j = 0; j < rounds; ++j)
    for (unsigned slot = 0; slot < count; ++slot) {
      unsigned k = (slot + j) % count;
      kernel *f = cases[k].call;
      batch(f, 500);
      u64 t = now();
      struct counter a = read_cycles(fd);
      batch(f, reps);
      struct counter b = read_cycles(fd);
      samples[j][k].ns = now() - t;
      samples[j][k].cycles = b.value - a.value;
      samples[j][k].enabled = b.enabled - a.enabled;
      samples[j][k].running = b.running - a.running;
#ifdef AUDIT
      samples[j][k].instructions = b.instructions - a.instructions;
#endif
      if (cpu() != id)
        quit(9);
    }
  print("cohort\t" COHORT "\n");
  print("cpu\t");
  field(id, '\t');
  print("perf_errno\t");
  field(fd < 0 ? -fd : 0, '\n');
  print("round\tvariant\tcalls\tns\tcycles\tenabled\trunning"
#ifdef AUDIT
        "\tinstructions"
#endif
        "\n");
  for (unsigned j = 0; j < rounds; ++j)
    for (unsigned k = 0; k < count; ++k) {
      field(j, '\t');
      print(cases[k].name);
      print("\t");
      field(reps, '\t');
      field(samples[j][k].ns, '\t');
      field(samples[j][k].cycles, '\t');
      field(samples[j][k].enabled, '\t');
#ifdef AUDIT
      field(samples[j][k].running, '\t');
      field(samples[j][k].instructions, '\n');
#else
      field(samples[j][k].running, '\n');
#endif
    }
}

asm(".text\n.global _start\n_start:\nldr x0, [sp]\nadd x1, sp, #8\nb start");
_Noreturn void start(long argc, char **argv) {
  verify();
  if (argc == 1)
    quit(0);
  if (argc != 2)
    quit(1);
  const char key[] = "measure";
  for (unsigned i = 0; i < sizeof key; ++i)
    if (argv[1][i] != key[i])
      quit(1);
  measure();
  quit(0);
}
