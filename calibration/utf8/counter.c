#include "meter.h"

// One worker, one pair of pinned counters. No warm-up or allocation inside.
static struct meter counters;
static struct totals start;
static uint64_t begin;

int prepare(void) {
  counters = open_meter();
  return counters.cpu;
}

void finish(void) { close_meter(counters); }

void tick(void) {
  start = read_meter(counters);
  begin = now();
}

void tock(const char *tag) {
  uint64_t end = now();
  struct totals stop = read_meter(counters);
  printf("%d\t%s", counters.cpu, tag);
  report(start, stop, end - begin);
}

void permute(unsigned *indices, unsigned count) { shuffle(indices, count); }

byte *pages(size_t bytes, bool large) {
  byte *p = arena(bytes, large);
  memset(p, 0, bytes);
  return p;
}

size_t backing(byte *p) { return huge_kib(p); }

void release(byte *p) { free(p); }
