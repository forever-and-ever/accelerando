#include "counters.h"

typedef u64 loop(const u64 *, u64);

#define PING(name, n) extern loop call_0_##name;
#include "cases.h"
#undef PING

/* A hop on any one register advances exactly one record. */
enum { records = 32, stride = 32 };
static _Alignas(4096) u64 table[records * stride];

struct cell {
  const char *name;
  loop *fn;
  unsigned calls;
  u64 expected;
};

#define PING(name, n) {#name, call_0_##name, n, (u64)table},
static const struct cell suite[] = {
#include "cases.h"
};
#undef PING
#include "trials.h"

static void verify(void) {
  for (unsigned i = 0; i < records; ++i)
    for (unsigned j = 0; j < stride; ++j)
      table[i * stride + j] = (u64)&table[(i + 1) % records * stride];
  for (unsigned i = 0; i < count; ++i)
    for (unsigned j = 0; j < records; ++j)
      if (suite[i].fn(&table[j * stride], 1) != table[j * stride])
        quit(8);
}

static void warm(const struct cell *c) {
  if (c->fn(table, 1024) != c->expected)
    quit(9);
}

static u64 measure(const struct cell *c) { return c->fn(table, c->calls); }
