#include "counters.h"

typedef void transform(const void *, u64, void *);
extern void relay(transform *, const void *, const void *, u64, void *, u64);

enum { capacity = 16384 };
static byte in[2][capacity] __attribute__((aligned(4096)));
static byte output[capacity] __attribute__((aligned(4096)));
static byte *const dest = output + 4096;

struct cell {
  const char *name;
  transform *fn;
  u64 calls, expected;
  unsigned from, to, sign, sectors;
};

#define CAST(fn, src, dst, sign, sectors) extern transform fn;
#include "matrix.h"
#undef CAST
#define CAST(fn, src, dst, sign, sectors) {#fn, fn, 16384, 0, src, dst, sign, sectors},
static const struct cell suite[] = {
#include "matrix.h"
};
#include "trials.h"

static unsigned length(const struct cell *c) { return c->sectors * 16 / c->to; }

static void verify(void) {
  u64 hz, vl;
  asm volatile("mrs %0,cntfrq_el0\n cntb %1" : "=&r"(hz), "=r"(vl));
  if (vl != 16 && vl != 32)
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
      c->fn(in[side], length(c), dest);
      for (unsigned i = 0; i < capacity; ++i) {
        unsigned j = i - 4096;
        byte value = 91;
        if (j < c->sectors * 16) {
          byte *p = in[side] + j / c->to * c->from;
          unsigned lane = j % c->to;
          if (lane < c->from)
            value = p[lane];
          else
            value = c->sign && (p[c->from - 1] & 128) ? 255 : 0;
        }
        if (output[i] != value)
          quit(20);
      }
    }
  }
  print("clock\t");
  field(hz, '\t');
  field(vl, '\n');
}

static void issue(const struct cell *c, u64 n) {
  relay(c->fn, in[0], in[1], length(c), dest, n);
}

static void warm(const struct cell *c) { issue(c, 8192); }

static u64 measure(const struct cell *c) {
  issue(c, c->calls);
  return 0;
}
