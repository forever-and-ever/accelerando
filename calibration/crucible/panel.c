#include "counters.h"

typedef void transform(const void *, u64, void *);
typedef void drive(transform *, const void *, const void *, u64, void *, u64);

struct cell {
  const char *name;
  transform *fn;
  drive *invoke;
  unsigned src, dst, sign, sectors;
};

#include "matrix.h"

enum {
  pairs = sizeof suite / sizeof *suite,
  tours = 3,
  calls = 131072,
  warm = 81920,
  block = 32,
  quarter = 32768,
  capacity = 16384
};

static byte src[2][capacity] __attribute__((aligned(4096)));
static byte dst[capacity] __attribute__((aligned(4096)));
static byte *const target = dst + 4096;
struct record {
  unsigned index;
  u64 start, time, cycles, instructions, enabled, running;
};
static struct record logbook[tours][pairs][4];

static unsigned elements(const struct cell *c) {
  return c->sectors * 16 / c->dst;
}

/* Use a different sector number in the first two lanes of every
   source group. Complement all lanes, including sign bits, on odd calls. */
static void prepare(const struct cell *c) {
  unsigned state = 233963;
  for (unsigned i = 0; i < capacity; i++) {
    state = state * 1664525 + 1013904223;
    src[0][i] = state >> 24;
  }
  for (unsigned i = 0; i < c->sectors; ++i) {
    byte *base = src[0] + i * (16 / c->dst) * c->src;
    base[0] = i + 1;
    base[c->src] = (i + 1) >> 8;
  }
  for (unsigned i = 0; i < capacity; i++)
    src[1][i] = ~src[0][i];
}

static void check(const struct cell *c) {
  prepare(c);
  unsigned n = elements(c);
  for (unsigned side = 0; side < 2; side++) {
    for (unsigned i = 0; i < capacity; i++)
      dst[i] = 91;
    c->fn(src[side], n, target);
    for (unsigned i = 0; i < n; i++) {
      byte *p = src[side] + i * c->src;
      byte extension = c->sign && (p[c->src - 1] & 128) ? 255 : 0;
      for (unsigned j = 0; j < c->dst; j++)
        if (target[i * c->dst + j] != (j < c->src ? p[j] : extension))
          quit(20);
    }
    for (byte *p = dst; p < target; ++p)
      if (*p != 91)
        quit(21);
    for (byte *p = target + n * c->dst; p < dst + capacity; ++p)
      if (*p != 91)
        quit(22);
  }
}

static void measure(const struct cell *c, long fd, u64 origin,
                    struct record *out) {
  unsigned n = elements(c);
  c->invoke(c->fn, src[0], src[1], n, target, warm);
  struct counts a = read_group(fd);
  u64 start = now();
  c->invoke(c->fn, src[0], src[1], n, target, calls);
  u64 elapsed = now() - start;
  struct counts b = read_group(fd);
  *out = (struct record){0,
                         start - origin,
                         elapsed,
                         b.cycles - a.cycles,
                         b.insns - a.insns,
                         b.enabled - a.enabled,
                         b.running - a.running};
}

static unsigned step(unsigned *state) {
  unsigned x = *state;
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  return *state = x;
}

static void gross(void) {
  unsigned order[pairs], rng = 551019;
  for (unsigned p = 0; p < pairs; ++p) {
    order[p] = p;
    for (unsigned k = 0; k < 2; k++)
      check(&suite[p][k]);
  }
  long leader = event(0, -1), insns = event(1, leader);
  u64 origin = now();
  for (unsigned i = 0; i < tours; i++) {
    for (unsigned j = pairs; j > 1; --j) {
      unsigned k = step(&rng) % j, t = order[j - 1];
      order[j - 1] = order[k];
      order[k] = t;
    }
    for (unsigned k = 0; k < pairs; k++) {
      unsigned p = order[k], first = (i + p) & 1;
      prepare(&suite[p][0]);
      for (unsigned j = 0; j < 4; ++j) {
        unsigned who = first ^ (j == 1 || j == 2);
        struct record *r = &logbook[i][k][j];
        measure(&suite[p][who], leader, origin, r);
        r->index = 2 * p + who;
      }
    }
  }
  if (invoke(57, insns, 0, 0, 0, 0) || invoke(57, leader, 0, 0, 0, 0))
    quit(23);
}

static u64 counter(void) {
  u64 x;
  asm volatile("isb\nmrs %0,cntvct_el0\nisb" : "=r"(x)::"memory");
  return x;
}

extern void chain(void);
struct durations {
  unsigned a, b, scalar;
};
static struct durations bars[4 * quarter];
static u64 gap;

static void phases(void) {
  u64 freq;
  asm volatile("mrs %0,cntfrq_el0" : "=r"(freq));
  if (freq != 1000000000)
    quit(24);
  for (unsigned i = 0; i < 4 * quarter; ++i)
    *(volatile unsigned *)&bars[i].a = 0;
  prepare(&suite[0][0]);
  u64 start = counter();
  for (unsigned i = 0; i < 4 * quarter; i++) {
    if (i == 2 * quarter) {
      do {
        chain();
      } while (counter() - start < 50000000);
      u64 end = counter();
      gap = end - start;
      start = end;
    }
    unsigned flip = i >= 2 * quarter;
    unsigned group = (i < quarter || i >= 3 * quarter) ? 0 : 7;
    relay(suite[group][1 - flip].fn, src[0], src[1], 4096, target, block);
    u64 a = counter();
    relay(suite[group][flip].fn, src[0], src[1], 4096, target, block);
    u64 b = counter(), c = b;
    if (i % 4 == 3) {
      chain();
      c = counter();
    }
    if (c - start > 1000000000)
      quit(25);
    bars[i] = (struct durations){a - start, b - a, c - b};
    start = c;
  }
}

asm(".text\n.global _start\n_start:\n b begin");
_Noreturn void begin(void) {
  singleton();
  gross();
  phases();
  singleton();
  print("tour\tvariant\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunnin"
        "g\n");
  for (unsigned i = 0; i < tours; i++)
    for (unsigned k = 0; k < pairs; k++)
      for (unsigned j = 0; j < 4; j++) {
        const struct record *r = &logbook[i][k][j];
        field(i, '\t');
        print(suite[r->index / 2][r->index % 2].name);
        print("\t");
        field(calls, '\t');
        field(r->start, '\t');
        field(r->time, '\t');
        field(r->cycles, '\t');
        field(r->instructions, '\t');
        field(r->enabled, '\t');
        field(r->running, '\n');
      }
  print("gap_ns\t");
  field(gap, '\n');
  print("first_ns\tsecond_ns\tscalar_ns\n");
  for (unsigned i = 0; i < 4 * quarter; ++i) {
    field(bars[i].a, '\t');
    field(bars[i].b, '\t');
    field(bars[i].scalar, '\n');
  }
  quit(0);
}
