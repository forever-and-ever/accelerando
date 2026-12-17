#include <stdlib.h>
#include <string.h>
enum { N = 4096 };
typedef unsigned char u8t;
typedef void kernel(u8t *, const u8t *, const u8t *, const u8t *, const u8t *);
static _Alignas(N) u8t pages[5][N];
#define X(name) extern kernel name;
#include "cases.h"
#undef X
static const struct {
  const char *name;
  kernel *call;
} cases[] = {
#define X(name) {#name, name},
#include "cases.h"
#undef X
};
int main(int argc, char **argv) {
  memset(pages, 0x5a, sizeof pages);
  if (argc != 3)
    return 2;
  for (unsigned k = 0; k < sizeof cases / sizeof *cases; ++k)
    if (!strcmp(cases[k].name, argv[1])) {
      for (long j = atol(argv[2]); j > 0; --j)
        cases[k].call(pages[4], pages[0], pages[1], pages[2], pages[3]);
      return 0;
    }
  return 2;
}
