#include "counters.h"

typedef void transform(const void *, u64, void *);
extern void relay(transform *, const void *, const void *, u64, void *, u64);

enum { capacity = 16384 };
static byte in[2][capacity] __attribute__((aligned(4096)));
static byte output[capacity] __attribute__((aligned(4096)));

struct cell {
  const char *name;
  transform *fn;
  u64 calls, expected;
  unsigned from, to, sign, bytes, offset, skew, pitch;
};

#include "offsets.h"
#include "trials.h"

static unsigned length(const struct cell *c) { return c->bytes / c->to; }

static byte reference(const struct cell *c, const byte *p, unsigned j) {
  if (j >= c->bytes)
    return 91;
  if (!c->from)
    return p[j % 8];
  unsigned lane = j % c->to, first = j / c->to * c->from;
  if (c->pitch)
    first = (j / c->pitch % 8) * 64 + (j % c->pitch) / 2;
  if (lane < c->from)
    return p[first + lane];
  return c->sign && (p[first + c->from - 1] & 128) ? 255 : 0;
}

static void verify(void) {
  u64 hz, vl;
  asm volatile("mrs %0,cntfrq_el0\n cntb %1" : "=&r"(hz), "=r"(vl));
  if (vl != 32)
    quit(12);
  unsigned rng = 233963;
  for (unsigned i = 0; i < capacity; ++i) {
    rng = rng * 1664525 + 1013904223;
    in[0][i] = rng >> 24;
    in[1][i] = ~in[0][i];
  }
  for (unsigned k = 0; k < count; ++k) {
    const struct cell *c = &suite[k];
    for (unsigned side = 0; side < 2; ++side) {
      for (unsigned i = 0; i < capacity; ++i)
        output[i] = 91;
      const byte *p = in[side] + c->offset;
      c->fn(p, length(c), output + 4096 + c->skew);
      for (unsigned i = 0; i < capacity; ++i)
        if (output[i] != reference(c, p, i - 4096 - c->skew))
          quit(20);
    }
  }
  print("clock\t");
  field(hz, '\t');
  field(vl, '\n');
}

static void issue(const struct cell *c, u64 n) {
  relay(c->fn, in[0] + c->offset, in[1] + c->offset, length(c),
        output + 4096 + c->skew, n);
}

static void warm(const struct cell *c) { issue(c, 4096); }

static u64 measure(const struct cell *c) {
  issue(c, c->calls);
  return 0;
}
