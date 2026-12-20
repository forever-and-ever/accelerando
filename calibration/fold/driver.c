#include "counters.h"

typedef u64 loop(const u64 *, u64);

#define CELL(label, fn, op, n, align, independent, calls) extern loop fn;
#include "cases.h"
#undef CELL

/* Reuse 32 hot records. A hop costs exactly one fold, with no mask,
   address addition or load after the returned word. */
enum { records = 32, stride = 32 };
static _Alignas(4096) u64 table[records * stride];

struct cell {
  const char *name;
  loop *fn;
  unsigned xor_mode, words, offset, calls;
  u64 expected;
};

#define CELL(label, fn, op, n, align, independent, calls)                       \
  {#label, fn, op, n, align, calls, (u64)&table[(independent)*stride + (align)%8]},
static const struct cell suite[] = {
#include "cases.h"
};
#undef CELL
#include "trials.h"

static u64 next(u64 x) { return x * 6364136223846793005ul + 1; }

static u64 *record(const struct cell *c, unsigned i) {
  /* Offset 8 selects the mixed ring; record zero stays at offset 0. */
  unsigned pos = c->offset == 8 ? (i * 29u ^ (i >> 2)) % 8 : c->offset;
  return &table[i * stride + pos];
}

static void verify(void) {
  u64 x = 998244353;
  for (unsigned i = 0; i < count; ++i) {
    const struct cell *c = &suite[i];
    if (!c->words || c->offset > 8 || c->offset + c->words > stride ||
        !c->calls || c->calls % records)
      quit(8);
    for (unsigned j = 0; j < 96; ++j) {
      u64 total = 0;
      for (unsigned k = 0; k < stride; ++k) {
        x = next(x);
        table[k] = j == 0 ? 0 : j == 1 ? (u64)-1 : x ^ (x >> 23);
      }
      for (unsigned k = 0; k < c->words; ++k) {
        u64 a = table[c->offset + k];
        total = c->xor_mode ? total ^ a : total + a;
      }
      if (c->fn(&table[c->offset], 1) != total)
        quit(9);
    }
  }
}

static void warm(const struct cell *c) {
  u64 seed = 271828;
  for (unsigned i = 0; i < records; ++i) {
    u64 *p = record(c, i);
    u64 to = (u64)record(c, (i + 1) % records);
    for (unsigned j = 1; j < c->words; ++j) {
      seed = next(seed);
      u64 v = seed ^ (seed >> 31);
      p[j - 1] = v;
      to = c->xor_mode ? to ^ v : to - v;
    }
    p[c->words - 1] = to;
  }
  if (c->fn(record(c, 0), 1024) != c->expected)
    quit(10);
}

static u64 measure(const struct cell *c) {
  return c->fn(record(c, 0), c->calls);
}
