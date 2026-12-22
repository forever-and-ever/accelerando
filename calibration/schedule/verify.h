#include "xor256.h"

extern xor256_fn xor256_stock;
static xor256_fn *const functions[] = {
    xor256_scalar, xor256_split, xor256_mixed, xor256_neon, xor256_stock,
};

#ifndef GRID
struct chunk {
  byte dst, left, right;
};
static const struct chunk moves[][4] = {
#include "moves.h"
};
_Static_assert(sizeof moves / sizeof *moves == count, "layout count");
#endif

#ifdef DESTINATIONS
static const byte destinations[][31] = {
#include "destinations.h"
};
_Static_assert(sizeof destinations / sizeof *destinations == count, "destination count");
#endif

static byte left[4096], right[4096], expected[4096];

static void clear(void) {
  for (unsigned i = 0; i < sizeof out; ++i) {
    out[i] = expected[i] = 0xa5;
    left[i] = a[i];
    right[i] = b[i];
  }
}

static void compare(void) {
  for (unsigned i = 0; i < sizeof out; ++i)
    if (a[i] != left[i] || b[i] != right[i] || out[i] != expected[i])
      quit(8);
}

static void answer(unsigned dst, const byte *x, const byte *y) {
  for (unsigned i = 0; i < 32; ++i)
    expected[dst + i] = x[i] ^ y[i];
}

static void verify(void) {
  u64 x = 2718281828;
  for (unsigned trial = 0; trial < 64; ++trial) {
    for (unsigned j = 0; j < sizeof a; ++j) {
      x = x * 6364136223846793005ul + 1;
      a[j] = x >> 56;
      b[j] = x >> 48;
    }
    unsigned d = 16 * ((trial * 17) % 255);
    const byte *l = a + 16 * (1 + trial);
    const byte *r = trial % 4 == 0 ? l : trial % 4 == 1 ? l - 16 :
                    trial % 4 == 2 ? l + 16 : b + 4064 - 16 * trial;
    for (unsigned k = 0; k < sizeof functions / sizeof *functions; ++k) {
      clear();
      answer(d, l, r);
      functions[k](out + d, l, r);
      compare();
    }
  }
#ifdef GRID
  for (unsigned i = 0; i < count; ++i) {
    clear();
    const byte *l = a + suite[i].left, *r = b + suite[i].right;
#ifndef READ_ONLY
    for (unsigned j = 0; j < suite[i].groups; ++j) {
#ifdef DESTINATIONS
      unsigned slot = destinations[i][j];
#else
      unsigned slot = j;
#endif
      answer(suite[i].dst + 128 * slot, l + 128 * j, r + 128 * j);
    }
#endif
    suite[i].run(out + suite[i].dst, l, r, 5);
    compare();
  }
#else
  /* XORing the two 16-byte halves of the first output recovers the
     input addresses. Both halves must participate in closing the chain. */
  for (unsigned i = 0; i < 16; ++i) {
    u64 ptr = i < 8 ? (u64)(a + 64) : (u64)(b + 192);
    a[64 + i] = b[192 + i] ^ a[80 + i] ^ b[208 + i] ^ (ptr >> (8 * (i % 8)));
  }
  for (unsigned k = 0; k < count; ++k) {
    clear();
    for (unsigned j = 0; j < 4; ++j) {
      struct chunk c = moves[k][j];
      answer(448 + 32 * c.dst, a + 64 + 32 * c.left, b + 192 + 32 * c.right);
    }
    suite[k].run(out + 448, a + 64, b + 192, 5);
    compare();
  }
#endif
}
