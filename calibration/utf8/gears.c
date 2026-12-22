// One measurement rank and up to two independent sources of memory traffic.
#include "meter.h"
#include <fcntl.h>
#include <immintrin.h>
#include <stdatomic.h>
#include <sys/stat.h>

enum { MiB = 1 << 20, ranks = 3, rounds = 11, slots = 16, pitch = 10 * MiB };
typedef uint64_t reader(const byte *, size_t);

extern reader accelerando_utf8, accelerando_utf8_brake, sentinel, gear;
enum kind { one, pair, single, brake };
struct arm {
  const char *name;
  reader *read;
  enum kind kind;
};

#include "gears.inc"

struct rank {
  _Alignas(64) _Atomic uint64_t bytes;
  _Atomic int ready;
  int cpu, cache;
};

struct job {
  struct rank peer[ranks];
  _Alignas(64) _Atomic int stop;
};

_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2 && ATOMIC_INT_LOCK_FREE == 2,
               "requires lock-free shared counters");

static unsigned number(const char *s, unsigned bound) {
  char *end;
  require(s && *s, "missing launch argument");
  unsigned long n = strtoul(s, &end, 10);
  require(!*end && n < bound, "bad launch argument");
  return (unsigned)n;
}

static struct job *shared(const char *name) {
  int fd = open(name, O_RDWR | O_NOFOLLOW);
  struct stat st;
  require(fd >= 0 && fstat(fd, &st) == 0 && S_ISREG(st.st_mode) &&
              st.st_uid == getuid() && (st.st_mode & 077) == 0 &&
              st.st_size == 4096,
          "expected a private zero-filled 4 KiB rendezvous");
  struct job *job = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  require(job != MAP_FAILED && close(fd) == 0, "shared mapping");
  return job;
}

static void join(struct job *job, unsigned rank, int cpu) {
  char file[128];
  snprintf(file, sizeof file, "/sys/devices/system/cpu/cpu%d/cache/index3/id",
           cpu);
  FILE *fp = fopen(file, "r");
  struct rank *r = &job->peer[rank];
  r->cpu = cpu;
  require(fp && fscanf(fp, "%d", &r->cache) == 1 && fclose(fp) == 0,
          "L3 identification");
  require(atomic_exchange(&r->ready, 1) == 0, "stale rendezvous");
}

static void synchronize(struct job *job, unsigned count) {
  uint64_t end = now() + UINT64_C(30000000000);
  for (unsigned r = 0; r < count; ++r) {
    while (!atomic_load(&job->peer[r].ready)) {
      require(now() < end, "missing co-reader");
      usleep(1000);
    }
    for (unsigned k = 0; k < r; ++k)
      require(job->peer[k].cache != job->peer[r].cache, "shared L3");
  }
}

static void fill(byte *p, size_t n) {
  for (size_t i = 0; i < n; i += 8) {
    uint64_t x =
        (((uint64_t)roll() << 32) | roll()) & UINT64_C(0x7f7f7f7f7f7f7f7f);
    memcpy(p + i, &x, 8);
  }
}

static volatile uint64_t observed;

static void pressure(struct job *job, unsigned rank, unsigned duty, int cpu) {
  enum { bytes = 96 * MiB, chunk = 128 * 1024 };
  byte *p = arena(bytes, false);
  fill(p, bytes);
  join(job, rank, cpu);
  size_t at = 0;
  while (!atomic_load(&job->stop)) {
    uint64_t begin = now();
    observed = sentinel(p + at, chunk);
    atomic_fetch_add_explicit(&job->peer[rank].bytes, chunk,
                              memory_order_relaxed);
    at = (at + chunk) % bytes;
    if (duty < 100) {
      uint64_t end = begin + (now() - begin) * 100 / duty;
      while (now() < end)
        _mm_pause();
    }
  }
  free(p);
}

struct sample {
  struct totals left, right;
  uint64_t ns;
};

static struct sample measure(struct meter m, reader *f, const byte *p, size_t n,
                             uint64_t expected, unsigned count) {
  uint64_t sum = 0;
  struct totals left = read_meter(m);
  uint64_t start = now();
  for (unsigned i = 0; i < count; ++i)
    sum += f(p, n);
  uint64_t end = now();
  struct totals right = read_meter(m);
  require(right.enabled > left.enabled &&
              right.running - left.running == right.enabled - left.enabled,
          "multiplexed");
  require(sum == expected * count, "bad reduction");
  return (struct sample){left, right, end - start};
}

struct field {
  byte *p;
  uint64_t sum, double_sum;
};

static struct field checks(byte *p, size_t n) {
  uint64_t sum = sentinel(p, n);
  uint64_t seam = 0;
  for (unsigned i = 0; i < 64; i += 8) {
    uint64_t word;
    memcpy(&word, p + (n - 3584) / 2 + i, 8);
    seam ^= word;
  }
  return (struct field){p, sum, sum ^ seam};
}

static uint64_t expect(struct field d, enum kind kind) {
  return kind == one ? d.sum : kind == pair ? d.double_sum : 1;
}

static uint64_t cycles(struct sample s) {
  return s.right.cycles - s.left.cycles;
}

static void test(struct job *job, struct meter m, bool trial, bool large,
                 size_t n) {
  bool cached = n < MiB;
  size_t slot_size = 8 * MiB + n % MiB;
  size_t size = (n + 2 * MiB - 1) & -(2 * MiB);
  byte *p = arena(size, large);
  fill(p, size);
  struct field d = checks(p, n);
  byte *space = NULL;
  struct field probe[slots];
  if (!cached) {
    space = arena(slots * pitch, large);
    fill(space, slots * pitch);
    for (unsigned i = 0; i < slots; ++i)
      probe[i] = checks(space + i * pitch, slot_size);
  }
  size_t kib = huge_kib(p), short_kib = space ? huge_kib(space) : 0;
  unsigned count = trial ? width : width - 2;
  unsigned slot = 0;
  for (unsigned r = 0; r < rounds; ++r) {
    unsigned order[count];
    shuffle(order, count);
    for (unsigned i = 0; i < count; ++i) {
      struct arm a = sweep[order[i]];
      bool dual = a.kind == pair || a.kind == brake;
      reader *match = dual ? sweep[0].read : gear;
      enum kind kind = dual ? pair : one;
      struct sample four = {0}, before = {0}, after = {0};
      uint64_t x = atomic_load(&job->peer[1].bytes);
      uint64_t y = atomic_load(&job->peer[2].bytes);
      uint64_t start = now();
      if (cached) {
        require(a.read(p, n) == expect(d, a.kind), "cache control");
      } else {
        struct field b = probe[slot++ % slots], c = probe[slot++ % slots];
        four = measure(m, sentinel, b.p, slot_size, b.sum, 1);
        before = measure(m, match, c.p, slot_size, expect(c, kind), 1);
      }
      struct sample actual =
          measure(m, a.read, p, n, expect(d, a.kind), cached ? 16 : 1);
      if (!cached) {
        struct field b = probe[slot++ % slots];
        after = measure(m, match, b.p, slot_size, expect(b, kind), 1);
      }
      uint64_t elapsed = now() - start;
      uint64_t dx = atomic_load(&job->peer[1].bytes) - x;
      uint64_t dy = atomic_load(&job->peer[2].bytes) - y;
      printf("%u\t%d\t%zu\t%zu\t%zu\t%s\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
             "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64,
             r, large, n, kib, short_kib, a.name, cycles(four), cycles(before),
             cycles(after), dx, dy, elapsed);
      report(actual.left, actual.right, actual.ns);
    }
  }
  free(space);
  free(p);
}

int main(int argc, char **argv) {
  require(argc == 3 && __builtin_cpu_supports("avx2"),
          "gears STATE PRIVATE_FILE");
  const unsigned states[][2] = {{0, 0},   {1, 60}, {2, 90}, {1, 15},
                                {1, 100}, {2, 65}, {2, 100}};
  unsigned state = number(argv[1], 7);
  unsigned count = number(getenv("SLURM_NTASKS"), ranks + 1);
  require(count == states[state][0] + 1, "unexpected rank count");
  unsigned id = number(getenv("SLURM_PROCID"), count);
  struct job *job = shared(argv[2]);
  struct meter m = open_meter();
  if (id) {
    pressure(job, id, states[state][1], m.cpu);
  } else {
    join(job, id, m.cpu);
    synchronize(job, count);
    printf("state\t%u", state);
    for (unsigned i = 0; i < count; ++i)
      printf("\t%d:%d", job->peer[i].cpu, job->peer[i].cache);
    puts("\nround\thuge\tbytes\tkib\tshort_"
         "kib\tarm\tfour\tbefore\tafter\tpeer1\tpeer2\telapsed\tcycles\tinstruc"
         "tions\tns");
    test(job, m, state >= 3, false, 256 * 1024);
    unsigned order[4];
    shuffle(order, 4);
    for (unsigned i = 0; i < 4; ++i)
      test(job, m, state >= 3, order[i] & 1, 64 * MiB + (order[i] >> 1) * 3584);
    atomic_store(&job->stop, 1);
  }
  close_meter(m);
  require(!munmap(job, 4096), "unmap");
}
