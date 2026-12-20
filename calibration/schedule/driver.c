/* Static, single-vCPU Linux worker. The case table and loops are generated together. */
#include "counters.h"
typedef void loop(byte *, const byte *, const byte *, u64);
#define CASE(name, groups, retired) extern loop name;
#define CELL(label, fn, groups, retired, d, l, r) extern loop fn;
#include "cases.h"
#undef CASE
#undef CELL
static const struct {
  const char *name;
  loop *run;
  unsigned groups;
  unsigned retired;
#ifdef GRID
  unsigned dst, left, right;
#endif
} suite[] = {
#define CASE(name, groups, retired) {#name, name, groups, retired},
#define CELL(label, fn, groups, retired, d, l, r) {#label, fn, groups, retired, d, l, r},
#include "cases.h"
#undef CASE
#undef CELL
};

enum { count = sizeof suite / sizeof *suite, rounds = 27, trips = 32768 };
static _Alignas(4096) byte a[4096], b[4096], out[4096];

#ifdef OUTPUT
#include "verify.h"
#endif

asm(".text\n.global _start\n_start:\n b begin");
_Noreturn void begin(void) {
  static struct {
    u64 cycles, instructions, ns, enabled, running;
  } samples[rounds][count];
  singleton();
  for (unsigned i = 0; i < sizeof a; ++i) {
    a[i] = 173 * i + 1;
    b[i] = 61 * i - 7;
    out[i] = 0xa5;
  }
#ifdef OUTPUT
  verify();
#endif
  long fd = event(0, -1);
  event(1, fd);
  for (unsigned j = 0; j < rounds; ++j) {
    for (unsigned k = 0; k < count; ++k) {
      unsigned i = (k + j) % count;
      loop *f = suite[i].run;
#ifdef GRID
      byte *dst = out + suite[i].dst;
      const byte *left = a + suite[i].left, *right = b + suite[i].right;
#else
      byte *dst = out + 448;
      const byte *left = a + 64, *right = b + 192;
#endif
      f(dst, left, right, 512);
      u64 t = now();
      struct counts x = read_group(fd);
      f(dst, left, right, trips);
      struct counts y = read_group(fd);
      samples[j][i].ns = now() - t;
      samples[j][i].cycles = y.cycles - x.cycles;
      samples[j][i].instructions = y.insns - x.insns;
      samples[j][i].enabled = y.enabled - x.enabled;
      samples[j][i].running = y.running - x.running;
    }
  }
  singleton();
  print("round\tvariant\tgroups\tcycles\tinstructions\tns\tenabled\trunning\n");
  for (unsigned j = 0; j < rounds; ++j)
    for (unsigned i = 0; i < count; ++i) {
      field(j, '\t');
      print(suite[i].name);
      print("\t");
      field(trips * suite[i].groups, '\t');
      field(samples[j][i].cycles, '\t');
      field(samples[j][i].instructions, '\t');
      field(samples[j][i].ns, '\t');
      field(samples[j][i].enabled, '\t');
      field(samples[j][i].running, '\n');
    }
  quit(0);
}
