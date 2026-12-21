#include "meter.h"

typedef struct line {
  struct line *next;
  byte pad[64 - sizeof(void *)];
} line;
_Static_assert(sizeof(line) == 64, "one pointer per line");

enum { lines = 1U << 21, steps = 1U << 19, rounds = 11 };

static void test(struct meter m, bool large) {
  line *data = arena(lines * sizeof(line), large);
  unsigned *cycle = malloc(lines * sizeof(unsigned));
  require(cycle != NULL, "allocate permutation");
  shuffle(cycle, lines);
  for (unsigned i = 0; i < lines; ++i)
    data[cycle[i]].next = &data[cycle[(i + 1) % lines]];
  const size_t kib = huge_kib(data);
  const unsigned chains[] = {1, 2, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 64};
  enum { count = sizeof chains / sizeof chains[0] };
  unsigned order[count];
  for (unsigned round = 0; round < rounds; ++round) {
    shuffle(order, count);
    for (unsigned j = 0; j < count; ++j) {
      unsigned k = chains[order[j]], len = steps / k;
      unsigned start = roll() % lines;
      line *head[64];
      for (unsigned i = 0; i < k; ++i)
        head[i] = &data[cycle[(start + i * (lines / k)) % lines]];
      struct totals a = read_meter(m);
      uint64_t before = now();
      for (unsigned n = 0; n < len; ++n)
        for (unsigned i = 0; i < k; ++i)
          head[i] = head[i]->next;
      uint64_t after = now();
      struct totals b = read_meter(m);
      for (unsigned i = 0; i < k; ++i)
        require(head[i] ==
                    &data[cycle[(start + i * (lines / k) + len) % lines]],
                "bad pointer chase");
      printf("%d\t%d\t%zu\t%u\t%u\t%u", m.cpu, large, kib, round, k, len * k);
      report(a, b, after - before);
    }
  }
  free(cycle);
  free(data);
}

int main(void) {
  struct meter m = open_meter();
  puts("cpu\tlarge\thuge_kib\tround\tchains\tlines\tcycles\tinstructions\tns");
  test(m, true);
  test(m, false);
  close_meter(m);
}
