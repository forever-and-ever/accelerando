#ifndef ACCELERANDO_SAD16_H
#define ACCELERANDO_SAD16_H

#include <stddef.h>
#include <stdint.h>

/* Read 16 bytes at each of 16 row starts. No alignment or disjointness required. */
int accelerando_sad16(const uint8_t *a, ptrdiff_t stride_a,
                      const uint8_t *b, ptrdiff_t stride_b);

#endif
