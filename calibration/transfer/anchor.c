#include "counters.h"

typedef void transform(const byte *, u64, byte *);
extern void relay(transform *, const byte *, const byte *, u64, byte *, u64);

enum { n = 8192 };
static byte even[n] __attribute__((aligned(4096)));
static byte odd[n] __attribute__((aligned(4096)));
static byte guarded[2 * n] __attribute__((aligned(4096)));
static byte *const out = guarded + n / 2;

struct cell {
  const char *name;
  transform *fn;
  u64 calls, expected;
  unsigned loads, writes, g, form;
};

#define ARM(tag, l, p, s, g, form) extern transform tag;
#include "tuples.h"
#undef ARM

#define ARM(tag, l, p, s, g, form) {#tag, tag, 8192, 0, l, (p) + (s), g, form},
static const struct cell suite[] = {
#include "tuples.h"
};
#undef ARM
#include "trials.h"

static u64 vl;

static u64 trips(const struct cell *c) {
  return n / ((c->form == 3 ? 8 * vl : 128) * c->g);
}

static void check(const struct cell *c, byte *src) {
  for (unsigned i = 0; i < sizeof guarded; ++i)
    guarded[i] = 91;
  c->fn(src, trips(c), out);
  for (unsigned i = 0; i < sizeof guarded; ++i) {
    unsigned j = i - n / 2;
    byte expected = 91;
    if (j < n && c->form == 3) {
      if (c->writes)
        expected = src[c->loads ? j : j % (8 * vl)];
    } else if (j < n && j % 128 < 32 * c->writes) {
      if (c->form == 2) {
        unsigned start = c->loads ? j & ~127u : 0;
        unsigned pair = (j % 128) / 32;
        expected = j % 2 ? 173 : src[start + 16*pair + j%16 + (j/16)%2];
      } else {
        expected = src[j % 128 < 32 * c->loads ? j : j % 128];
      }
    }
    if (guarded[i] != expected)
      quit(16);
  }
}

static void verify(void) {
  u64 hz;
  asm volatile("mrs %0,cntfrq_el0\n cntb %1" : "=&r"(hz), "=r"(vl));
  if (vl != 16 && vl != 32)
    quit(12);
  unsigned rng = 31721;
  for (unsigned i = 0; i < n; ++i) {
    rng = rng * 1664525 + 1013904223;
    even[i] = rng >> 24;
    odd[i] = ~even[i];
  }
  for (unsigned i = 0; i < count; ++i) {
    check(&suite[i], even);
    check(&suite[i], odd);
  }
  print("clock\t");
  field(hz, '\t');
  field(vl, '\n');
}

static void warm(const struct cell *c) {
  relay(c->fn, even, odd, trips(c), out, 384);
}

static u64 measure(const struct cell *c) {
  relay(c->fn, even, odd, trips(c), out, c->calls);
  return 0;
}
