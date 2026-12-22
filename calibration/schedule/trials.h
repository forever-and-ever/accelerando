/* The including worker supplies suite[], verify(), and measure(). */
enum { count = sizeof suite / sizeof *suite, rounds = 27 };

struct sample {
  u64 start, ns, cycles, insns, enabled, running;
};

static void verify(void);
static void warm(const struct cell *);
static u64 measure(const struct cell *c);

static void time_cell(const struct cell *c, long fd, u64 start,
                      struct sample *s) {
  u64 t = now();
  struct counts x = read_group(fd);
  u64 value = measure(c);
  struct counts y = read_group(fd);
  s->ns = now() - t;
  s->start = t - start;
  s->cycles = y.cycles - x.cycles;
  s->insns = y.insns - x.insns;
  s->enabled = y.enabled - x.enabled;
  s->running = y.running - x.running;
  if (value != c->expected)
    quit(11);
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
      warm(&suite[i]);
      time_cell(&suite[i], fd, origin, &samples[j][i]);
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
