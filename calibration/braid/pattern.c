#include "counters.h"

typedef byte Vector __attribute__((vector_size(16)));
struct pattern {
  Vector a, b;
};
typedef void fill(byte *, struct pattern);
extern void call_many(fill *, byte *, const byte *, const byte *, u64);
struct cell {
  const char *name;
  fill *fn;
  u64 calls, expected;
};

#define RUN(name) extern fill name;
#include "arms.h"
#undef RUN
#define RUN(name) {#name, name, 8192, 0},
static const struct cell suite[] = {
#include "arms.h"
};
#undef RUN
#include "trials.h"

enum { size = 8192 };
static byte page[2 * size] __attribute__((aligned(4096)));
static byte *const dst = page + size / 2;
static struct pattern source[2];

static void check(const struct cell *c, unsigned side) {
  const byte *data = (const byte *)&source[side];
  for (unsigned i = 0; i < sizeof page; ++i)
    page[i] = 91;
  c->fn(dst, source[side]);
  for (unsigned i = 0; i < sizeof page; ++i) {
    unsigned j = i - size / 2;
    if (page[i] != (j < size ? data[j % 32] : 91))
      quit(19);
  }
}

static void verify(void) {
  _Static_assert(sizeof(struct pattern) == 32, "pattern layout");
  for (unsigned j = 0; j < 32; ++j) {
    byte v = 17 + 71 * j;
    ((byte *)&source[0])[j] = v;
    ((byte *)&source[1])[j] = ~v;
  }
  for (unsigned i = 0; i < count; ++i) {
    check(&suite[i], 0);
    check(&suite[i], 1);
  }
  u64 hz, vl;
  asm volatile("mrs %0,cntfrq_el0\n cntb %1" : "=&r"(hz), "=r"(vl));
  print("clock\t");
  field(hz, '\t');
  field(vl, '\n');
}

static void issue(const struct cell *c, u64 n) {
  call_many(c->fn, dst, (const byte *)&source[0], (const byte *)&source[1], n);
}

static void warm(const struct cell *c) { issue(c, 384); }

static u64 measure(const struct cell *c) {
  issue(c, c->calls);
  return 0;
}
