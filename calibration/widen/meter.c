#include "counters.h"

extern int getpagesize(void);
extern void *mmap(void *, u64, int, int, int, long);
extern int mprotect(void *, u64, int);
extern int munmap(void *, u64);
extern int printf(const char *, ...);
extern int fflush(void *);

typedef void transform(const void *, u64, void *);

enum pattern { fixed, sorted, shuffled, stream, many };
enum { rounds = 27, batch = 128, ring = 1024, pad = 131072 };
struct cell {
  const char *name;
  transform *fn;
  unsigned src, dst, count, before, after, calls;
  enum pattern pattern;
};
struct kernel {
  transform *fn;
  unsigned src, dst, sign;
};
#include "matrix.h"
enum { count = sizeof cells / sizeof cells[0] };

struct sample {
  unsigned i;
  u64 t, ns, cycles, retired, enabled, running;
};
static struct sample samples[rounds][count];

static unsigned random_word(unsigned *seed) {
  unsigned x = *seed;
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  return *seed = x;
}

static byte *region(u64 size, int protection) {
  byte *p = mmap(0, size, protection, 0x22, -1, 0);
  if (p == (void *)-1)
    quit(20);
  return p;
}

/* Sweep an entire lap of edge lengths at both ends of guarded pages.
   The minimum at the start of a page touches exactly 26 sectors. */
static void check(void) {
  u64 page = getpagesize();
  if (page < 4096)
    quit(21);
  byte *map = region(5 * page, 0);
  byte *input = map + page, *output = map + 3 * page;
  if (mprotect(input, page, 3) || mprotect(output, page, 3))
    quit(22);
  unsigned state = 218281;
  for (unsigned i = 0; i < page; i++)
    input[i] = random_word(&state);
  if (mprotect(input, page, 1))
    quit(23);
  for (u64 k = 0; k < sizeof kernels / sizeof kernels[0]; k++) {
    struct kernel f = kernels[k];
    for (u64 n = 400 / f.dst + 1; n <= 544 / f.dst; ++n) {
      for (unsigned side = 0; side < 4; side++) {
        byte *p = input + ((side & 1) ? page - n * f.src : 0);
        byte *q = output + ((side & 2) ? page - n * f.dst : 0);
        for (u64 j = 0; j < page; ++j)
          output[j] = 91;
        f.fn(p, n, q);
        for (u64 i = 0; i < n; i++) {
          byte *source = p + i * f.src;
          byte extra = f.sign && (source[f.src - 1] & 128) ? 255 : 0;
          for (unsigned j = 0; j < f.dst; j++) {
            if (q[i * f.dst + j] != (j < f.src ? source[j] : extra))
              quit(24);
          }
        }
        for (byte *a = output; a < q; ++a)
          if (*a != 91)
            quit(25);
        for (byte *a = q + n * f.dst; a < output + page; ++a)
          if (*a != 91)
            quit(26);
      }
    }
  }
  if (munmap(map, 5 * page))
    quit(27);
}

struct call {
  const void *input;
  u64 n;
  void *output;
};

static void shuffle(unsigned *p, unsigned n, unsigned *seed) {
  for (unsigned j = n - 1; j; --j) {
    unsigned i = random_word(seed) % (j + 1);
    unsigned tmp = p[j];
    p[j] = p[i];
    p[i] = tmp;
  }
}

/* Alternate two inputs with opposite high bits to change at least
   one byte of each sector, even on repeated hot invocations. */
static unsigned steps(struct cell c, struct call *seq, byte *src, byte *dst) {
  if (c.src * c.count + c.before > pad || c.dst * c.count + c.after > pad ||
      c.before % c.src || c.after % c.dst || c.calls % 2 || !c.calls)
    quit(28);
  if (c.pattern == stream) {
    if (c.src != 1 || c.dst != 2 || c.count != 4096 || c.before || c.after)
      quit(29);
    unsigned indices[ring], state = 63219;
    for (unsigned i = 0; i < ring; i++)
      indices[i] = i;
    shuffle(indices, ring, &state);
    for (unsigned i = 0; i < ring; i++) {
      unsigned j = indices[i];
      seq[i] = (struct call){src + 4096 * j, c.count, dst + 8192 * j};
    }
    return ring;
  }
  if (c.pattern != fixed) {
    if (c.src != 1 || c.dst != 2)
      quit(30);
    unsigned indices[batch], state = 7817;
    for (unsigned i = 0; i < batch; i++)
      indices[i] = i;
    if (c.pattern != sorted)
      shuffle(indices, batch, &state);
    for (unsigned i = 0; i < batch; i++) {
      unsigned j = indices[i];
      unsigned n = c.pattern == many ? 1 + j * 16 : 3842 + j * 4;
      seq[i] = (struct call){src + (i % 2) * pad + j % 64, n, dst + c.after};
    }
    return batch;
  }
  seq[0] = (struct call){src + c.before, c.count, dst + c.after};
  seq[1] = (struct call){src + pad + c.before, c.count, dst + c.after};
  return 2;
}

__attribute__((noinline)) static void
burst(transform *fn, const struct call *seq, unsigned size, unsigned calls) {
  if (size == 2) {
    struct call a = seq[0], b = seq[1];
    for (unsigned i = 0; i < calls; i += 2) {
      fn(a.input, a.n, a.output);
      fn(b.input, b.n, b.output);
    }
  } else {
    for (unsigned i = 0; i < calls; i++) {
      const struct call *call = &seq[i & (size - 1)];
      fn(call->input, call->n, call->output);
    }
  }
}

void measure(void) {
  singleton();
  check();
  const u64 len = 4096 * ring;
  byte *src = region(len, 3), *dst = region(2 * len, 3);
  unsigned state = 314159;
  for (u64 i = 0; i < len; i++) {
    src[i] = (random_word(&state) & 127) | ((i / pad & 1) << 7);
    dst[2 * i] = 13;
    dst[2 * i + 1] = 237;
  }
  if (mprotect(src, len, 1))
    quit(31);
  unsigned order[count];
  for (unsigned i = 0; i < count; i++)
    order[i] = i;
  long group = event(0, -1), insns = event(1, group);
  struct call seq[ring];
  u64 start = now();
  for (unsigned r = 0; r < rounds; r++) {
    shuffle(order, count, &state);
    for (unsigned k = 0; k < count; k++) {
      unsigned i = order[k];
      struct cell c = cells[i];
      unsigned size = steps(c, seq, src, dst);
      burst(c.fn, seq, size, size > 128 ? size : 128);
      struct counts a = read_group(group);
      u64 t = now();
      burst(c.fn, seq, size, c.calls);
      u64 ns = now() - t;
      struct counts b = read_group(group);
      samples[r][k] = (struct sample){i,
                                      t - start,
                                      ns,
                                      b.cycles - a.cycles,
                                      b.insns - a.insns,
                                      b.enabled - a.enabled,
                                      b.running - a.running};
    }
  }
  if (invoke(57, insns, 0, 0, 0, 0) || invoke(57, group, 0, 0, 0, 0))
    quit(32);
  singleton();
  if (munmap(src, len) || munmap(dst, 2 * len))
    quit(33);
  printf("round\tvariant\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunn"
         "ing\n");
  for (unsigned r = 0; r < rounds; r++)
    for (unsigned k = 0; k < count; k++) {
      struct sample x = samples[r][k];
      struct cell c = cells[x.i];
      printf("%u\t%s\t%u\t%lu\t%lu\t%lu\t%lu\t%lu\t%lu\n", r, c.name, c.calls,
             x.t, x.ns, x.cycles, x.retired, x.enabled, x.running);
    }
  if (fflush(0))
    quit(34);
}
