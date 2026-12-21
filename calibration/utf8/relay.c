// Each reader runs in its own scheduler rank and last-level cache.
#define prepare meter_start
#define finish meter_stop
#include "column.c"
#undef finish
#undef prepare
#include "pressure.h"

static struct job *crew;
static unsigned count;
static uint64_t since;

int prepare(void) {
  count = number(getenv("SLURM_NTASKS"), ranks + 1);
  unsigned id = number(getenv("SLURM_PROCID"), count);
  crew = shared(getenv("RELAY_SHARE"));
  int cpu = meter_start();
  if (id) {
    pressure(crew, id, 100, cpu);
    meter_stop();
    _Exit(0);
  }
  join(crew, id, cpu);
  synchronize(crew, count);
  since = now();
  return cpu;
}

void finish(void) {
  atomic_store(&crew->stop, 1);
  uint64_t elapsed = now() - since;
  meter_stop();
  printf("relay\t%" PRIu64, elapsed);
  for (unsigned i = 0; i < count; ++i) {
    struct rank *r = &crew->peer[i];
    printf("\t%d:%d:%" PRIu64, r->cpu, r->cache, atomic_load(&r->bytes));
  }
  puts("");
  require(!munmap(crew, 4096), "unmap");
}
