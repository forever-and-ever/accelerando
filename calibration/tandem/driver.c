#include "counters.h"

typedef void loop(byte *, const byte *, const byte *, u64, u64);

#define CELL(label, fn, d, a, b, n, span) extern loop fn;
#include "cases.h"
#undef CELL

struct cell {
  const char *name;
  loop *fn;
  unsigned dst, left, right, calls, span;
};

static const struct cell suite[] = {
#define CELL(label, fn, d, a, b, n, span) {#label, fn, d, a, b, n, span},
#include "cases.h"
#undef CELL
};

enum {
  count = sizeof suite / sizeof *suite,
  rounds = 27,
  room = 32 * WIDTH + 384,
  guard = 128
};

static _Alignas(4096) byte a[room], b[room], out[room];
static byte aa[room], bb[room], expected[room];

/* Bit WIDTH of the last output word determines the next address. */
static void alternate(byte *l, byte *r) {
  _Static_assert(WIDTH >= 256 && WIDTH < 65536 && !(WIDTH & (WIDTH - 1)),
                 "index bit");
  unsigned bit = WIDTH >> 8;
  for (unsigned i = 0; i < 2; ++i) {
    unsigned pos = i * WIDTH + WIDTH - 7;
    r[pos] = (r[pos] & ~bit) | ((l[pos] ^ ((1 - i) * bit)) & bit);
  }
}

static void verify(void) {
  u64 x = 314159;
  for (unsigned i = 0; i < room; ++i) {
    x = x * 6364136223846793005ul + 1;
    a[i] = x >> 56;
    b[i] = x >> 48;
  }
  for (unsigned i = 0; i < count; ++i) {
    const struct cell *c = &suite[i];
    if (c->dst > 176 || c->left > 176 || c->right > 176 || c->span > 32 ||
        !c->span || (c->span & (c->span - 1)) || !c->calls)
      quit(8);
    byte *d = out + guard + c->dst, *l = a + guard + c->left,
         *r = b + guard + c->right;
    if (c->span == 2)
      alternate(l, r);
    for (unsigned j = 0; j < room; ++j) {
      aa[j] = a[j];
      bb[j] = b[j];
      out[j] = expected[j] = 0xa5;
    }
    for (unsigned j = 0; j < c->span * WIDTH; ++j)
      expected[guard + c->dst + j] = l[j] ^ r[j];
    c->fn(d, l, r, c->span, (c->span - 1) * WIDTH);
    for (unsigned j = 0; j < room; ++j)
      if (aa[j] != a[j] || bb[j] != b[j] || out[j] != expected[j])
        quit(9);
  }
}

struct sample {
  u64 start, ns, cycles, insns, enabled, running;
};

static void measure(const struct cell *c, long fd, u64 start,
                    struct sample *s) {
  byte *d = out + guard + c->dst, *l = a + guard + c->left,
       *r = b + guard + c->right;
  u64 mask = (c->span - 1) * WIDTH;
  if (c->span == 2)
    alternate(l, r);
  c->fn(d, l, r, 512, mask);
  u64 t = now();
  struct counts x = read_group(fd);
  c->fn(d, l, r, c->calls, mask);
  struct counts y = read_group(fd);
  s->ns = now() - t;
  s->start = t - start;
  s->cycles = y.cycles - x.cycles;
  s->insns = y.insns - x.insns;
  s->enabled = y.enabled - x.enabled;
  s->running = y.running - x.running;
}

asm(".text\n.global _start\n_start:\n b begin");
_Noreturn void begin(void) {
  static struct sample samples[rounds][count];
  unsigned order[count];
  singleton();
  verify();
  long fd = event(0, -1);
  event(1, fd);
  u64 origin = now(), seed = 161803;
  for (unsigned i = 0; i < count; ++i)
    order[i] = i;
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
      measure(&suite[i], fd, origin, &samples[j][i]);
    }
  }
  singleton();
  print("round\tvariant\tburst\tcalls\tstart\tns\tcycles\tinstructions\tenabled"
        "\trunning\n");
  for (unsigned j = 0; j < rounds; ++j)
    for (unsigned i = 0; i < count; ++i) {
      const struct sample *s = &samples[j][i];
      field(j, '\t');
      print(suite[i].name);
      print("\t0\t");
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
