#include "counters.h"
#include "mask.h"

typedef void loop(byte *, const byte *, const byte *, u64 calls, u64 byte_mask);

enum operation { intersect, unite, difference, subtract };
enum {
  width = ACCELERANDO_MASK_BYTES,
  blocks = 8192,
  rounds = 27,
  bursts = 128
};
_Static_assert(width == 8192, "caller stride");

#define CELL(label, f, op, ours, d, a, b, n, run, reps, alias) extern loop f;
#include "cases.h"
#undef CELL

struct cell {
  const char *name;
  loop *fn;
  enum operation op;
  unsigned ours, dst, left, right, calls, span, repetitions, inplace;
};

static const struct cell suite[] = {
#define CELL(label, f, op, ours, d, a, b, n, run, reps, alias)                 \
  {#label, f, op, ours, d, a, b, n, run, reps, alias},
#include "cases.h"
#undef CELL
};

enum { count = sizeof suite / sizeof *suite };
static _Alignas(4096) byte a[blocks * width], b[blocks * width],
    out[blocks * width];
static byte aa[width + 128], bb[width + 128], expected[width + 128];

static byte answer(enum operation op, byte l, byte r) {
  switch (op) {
  case intersect:
    return l & r;
  case unite:
    return l | r;
  case difference:
    return l ^ r;
  case subtract:
    return l & ~r;
  }
  quit(8);
}

/* Read both operands before any output. Exercise overlap only on
   implementations whose source contract permits it. */
static void verify(const struct cell *c, unsigned alias) {
  for (unsigned j = 0; j < sizeof aa; ++j) {
    aa[j] = a[j];
    bb[j] = b[j];
    out[j] = expected[j] = (byte)(j + 19);
  }
  byte *d = out + c->dst;
  const byte *l = a + c->left, *r = b + c->right;
  switch (alias) {
  case 1:
    l = d;
    break;
  case 2:
    r = d;
    break;
  case 3:
    l = r = d;
    break;
  case 4:
    r = l + 16;
    break;
  }
  for (unsigned j = 0; j < width; ++j)
    expected[c->dst + j] = answer(c->op, l[j], r[j]);
  c->fn(d, l, r, 1, 0);
  for (unsigned j = 0; j < sizeof aa; ++j)
    if (aa[j] != a[j] || bb[j] != b[j] || out[j] != expected[j])
      quit(8);
}

static void populate(void) {
  u64 x = 2718281828;
  for (unsigned j = 0; j < sizeof out; ++j) {
    x = x * 6364136223846793005ul + 1;
    a[j] = x >> 56;
    b[j] = x >> 48;
    out[j] = 0xa5;
  }
  for (unsigned i = 0; i < count; ++i) {
    const struct cell *c = suite + i;
    if (c->dst > 112 || c->left > 112 || c->right > 112 || !c->span ||
        (c->span & (c->span - 1)) || c->span > blocks ||
        (c->span == blocks && (c->dst || c->left || c->right)) ||
        c->repetitions > bursts || !c->calls ||
        (c->inplace && (!c->ours || c->span != 1 || c->inplace > 3)))
      quit(9);
    for (unsigned k = 0; k < (c->ours ? 5u : 1u); ++k)
      verify(c, k);
  }
}

struct sample {
  u64 start, ns, cycles, insns, enabled, running;
};

static void collect(long fd, u64 origin, const struct cell *c,
                    struct sample *s) {
  byte *d = out + c->dst;
  const byte *l = a + c->left, *r = b + c->right;
  if (c->inplace & 1)
    l = d;
  if (c->inplace & 2)
    r = d;
  u64 mask = (c->span - 1) * width;
  c->fn(d, l, r, c->repetitions > 1 ? 64 : 512, mask);
  u64 t = now();
  struct counts x = read_group(fd);
  c->fn(d, l, r, c->calls, mask);
  struct counts y = read_group(fd);
  s->ns = now() - t;
  s->start = t - origin;
  s->cycles = y.cycles - x.cycles;
  s->insns = y.insns - x.insns;
  s->enabled = y.enabled - x.enabled;
  s->running = y.running - x.running;
}

asm(".text\n.global _start\n_start:\n b begin");
_Noreturn void begin(void) {
  static struct sample samples[rounds][SAMPLE_COUNT];
  unsigned order[count], offset[count];
  unsigned total = 0;
  singleton();
  for (unsigned i = 0; i < count; ++i) {
    order[i] = i;
    offset[i] = total;
    total += suite[i].repetitions;
  }
  if (total != SAMPLE_COUNT)
    quit(10);
  populate();
  long fd = event(0, -1);
  event(1, fd);
  u64 origin = now(), seed = 314159;
  for (unsigned j = 0; j < rounds; ++j) {
    for (unsigned k = count; k > 1; --k) {
      seed = seed * 6364136223846793005ul + 1;
      unsigned v = (seed >> 32) % k;
      unsigned t = order[v];
      order[v] = order[k - 1];
      order[k - 1] = t;
    }
    for (unsigned k = 0; k < count; ++k) {
      unsigned i = order[k];
      for (unsigned l = 0; l < suite[i].repetitions; ++l)
        collect(fd, origin, &suite[i], &samples[j][offset[i] + l]);
    }
  }
  singleton();
  print("round\tvariant\tburst\tcalls\tstart\tns\tcycles\tinstructions\tenabled"
        "\trunning\n");
  for (unsigned j = 0; j < rounds; ++j)
    for (unsigned i = 0; i < count; ++i)
      for (unsigned l = 0; l < suite[i].repetitions; ++l) {
        const struct sample *s = &samples[j][offset[i] + l];
        field(j, '\t');
        print(suite[i].name);
        print("\t");
        field(l, '\t');
        field(suite[i].calls, '\t');
        field(s->start, '\t');
        field(s->ns, '\t');
        field(s->cycles, '\t');
        field(s->insns, '\t');
        field(s->enabled, '\t');
        field(s->running, '\n');
      }
  quit(0);
}
