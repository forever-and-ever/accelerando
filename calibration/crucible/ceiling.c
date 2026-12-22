#include "counters.h"

typedef void transform(const void *, u64, void *);
extern void relay(transform *, const void *, const void *, u64, void *, u64);
extern void chain(void);

enum flavor { fill, wide, octet, zero };
struct trial {
  const char *name;
  transform *fn;
  enum flavor kind;
  unsigned skew;
  unsigned calls;
};
#include "battery.h"

enum {
  span = 8192,
  count = sizeof panel / sizeof *panel,
  rounds = 6,
  band = 32768
};
static byte dst[2 * span] __attribute__((aligned(4096)));
static byte in[2][span] __attribute__((aligned(4096)));
static byte *const base = dst + 4096;

static unsigned line_size;
static void features(const u64 *p) {
  /* Skip argv and envp to reach the kernel's auxiliary vector. */
  p += p[0] + 2;
  while (*p)
    ++p;
  ++p;
  u64 a = 0, b = 0, c = 0, id;
  for (; p[0]; p += 2) {
    if (*p == 16)
      a = p[1];
    if (*p == 26)
      b = p[1];
    if (*p == 29)
      c = p[1];
  }
  asm volatile("mrs %0,dczid_el0" : "=r"(id));
  line_size = (id & 16) ? 0 : 4u << (id & 15);
  print("sve\tsve2\tsme\tmops\tls64\tzva_bytes\n");
  field(a >> 22 & 1, '\t');
  field(b >> 1 & 1, '\t');
  field(b >> 23 & 1, '\t');
  field(b >> 43 & 1, '\t');
  field(c >> 3 & 1, '\t');
  field(line_size, '\n');
  if (!(a >> 22 & 1))
    quit(40);
  u64 vl;
  asm volatile("cntb %0" : "=r"(vl));
  if (vl != 16)
    quit(41);
}

static unsigned source(enum flavor f) { return f == wide ? 4 : 1; }
static unsigned length(enum flavor f) { return f == fill ? span : span / 8; }

static void prepare(enum flavor f) {
  unsigned state = 233963;
  for (unsigned i = 0; i < span; i++) {
    state = state * 1664525 + 1013904223;
    in[0][i] = (f == fill) ? 91 : state >> 24;
  }
  if (f != fill)
    for (unsigned i = 0; i < span / 16; ++i) {
      byte *p = in[0] + 2 * i * source(f);
      p[0] = i + 1;
      p[source(f)] = (i + 1) >> 8;
    }
  for (unsigned i = 0; i < span; ++i)
    in[1][i] = ~in[0][i];
}

static void verify(const struct trial *c) {
  prepare(c->kind);
  byte *out = base + c->skew;
  unsigned src = source(c->kind), n = length(c->kind), step = span / n;
  for (unsigned s = 0; s < 2; s++) {
    for (unsigned j = 0; j < sizeof dst; j++)
      dst[j] = 199;
    c->fn(in[s], n, out);
    for (unsigned j = 0; j < span; j++) {
      unsigned k = j % step;
      byte b = (k >= src) ? 0 : in[s][(j / step) * src + k];
      if (out[j] != b)
        quit(42);
    }
    for (byte *p = dst; p < out; ++p)
      if (*p != 199)
        quit(43);
    for (byte *p = out + span; p < dst + sizeof dst; ++p)
      if (*p != 199)
        quit(44);
  }
}

struct row {
  const struct trial *c;
  u64 start, ns, ticks, retired, enabled, running;
};
static struct row samples[rounds][count];

static int available(const struct trial *c) {
  return c->kind != zero || line_size == 64;
}

static void probe(void) {
  unsigned order[count];
  for (unsigned i = 0; i < count; i++) {
    order[i] = i;
    if (available(&panel[i]))
      verify(&panel[i]);
  }
  long lead = event(0, -1), ins = event(1, lead);
  u64 seed = 331773, origin = now();
  for (unsigned r = 0; r < rounds; r++) {
    for (unsigned i = count; i > 1; --i) {
      seed = seed * 6364136223846793005ul + 1;
      unsigned j = (seed >> 32) % i, tmp = order[j];
      order[j] = order[i - 1];
      order[i - 1] = tmp;
    }
    for (unsigned i = 0; i < count; i++) {
      const struct trial *c = &panel[order[i]];
      if (!available(c))
        continue;
      prepare(c->kind);
      unsigned n = length(c->kind);
      byte *out = base + c->skew;
      relay(c->fn, in[0], in[1], n, out, c->calls * 5 / 8);
      struct counts a = read_group(lead);
      u64 start = now();
      relay(c->fn, in[0], in[1], n, out, c->calls);
      u64 ns = now() - start;
      struct counts b = read_group(lead);
      samples[r][i] = (struct row){c,
                                   start - origin,
                                   ns,
                                   b.cycles - a.cycles,
                                   b.insns - a.insns,
                                   b.enabled - a.enabled,
                                   b.running - a.running};
    }
  }
  if (invoke(57, ins, 0, 0, 0, 0) || invoke(57, lead, 0, 0, 0, 0))
    quit(45);
}

static u64 clock_ns(void) {
  u64 x;
  asm volatile("isb\nmrs %0,cntvct_el0\nisb" : "=r"(x)::"memory");
  return x;
}

static struct {
  unsigned a, b, c;
} timepiece[4 * band];
static void dilute(void) {
  u64 hz;
  asm volatile("mrs %0,cntfrq_el0" : "=r"(hz));
  if (hz != 1000000000)
    quit(46);
  prepare(wide);
  for (unsigned i = 0; i < 4 * band; i++)
    *(volatile unsigned *)&timepiece[i].a = 0;
  const unsigned reps[] = {0, 1, 2, 6};
  u64 start = clock_ns();
  for (unsigned i = 0; i < 4 * band; i++) {
    unsigned k = reps[i / band];
    relay(strip_s1_u8_16, in[0], in[1], 4096, base, 32);
    u64 a = clock_ns();
    relay(strip_p1_u8_16, in[0], in[1], 4096, base, 32);
    u64 b = clock_ns();
    for (unsigned j = 0; j < k; j++)
      chain();
    u64 c = clock_ns();
    if (c - start > 1000000000)
      quit(47);
    timepiece[i].a = a - start;
    timepiece[i].b = b - a;
    timepiece[i].c = c - b;
    start = c;
  }
}

asm(".text\n.global _start\n_start:\n mov x0,sp\n b begin");
_Noreturn void begin(const u64 *stack) {
  singleton();
  features(stack);
  probe();
  dilute();
  singleton();
  print("round\tname\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunning"
        "\n");
  for (unsigned r = 0; r < rounds; r++) {
    for (unsigned i = 0; i < count; i++) {
      const struct row *p = &samples[r][i];
      if (!p->c)
        continue;
      field(r, '\t');
      print(p->c->name);
      print("\t");
      field(p->c->calls, '\t');
      field(p->start, '\t');
      field(p->ns, '\t');
      field(p->ticks, '\t');
      field(p->retired, '\t');
      field(p->enabled, '\t');
      field(p->running, '\n');
    }
  }
  print("str_ns\tstp_ns\tidle_ns\n");
  for (unsigned i = 0; i < 4 * band; i++) {
    field(timepiece[i].a, '\t');
    field(timepiece[i].b, '\t');
    field(timepiece[i].c, '\n');
  }
  quit(0);
}
