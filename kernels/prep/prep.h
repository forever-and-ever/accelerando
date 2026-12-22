#pragma once
#include <stddef.h>
#include <stdint.h>

typedef void prep_fn(int16_t *tmp, const uint8_t *src, ptrdiff_t stride,
                     int w, int h, int mx, int my);

// AAPCS64, little endian, Advanced SIMD. The 64-byte-aligned temporary
// holds 4096 samples and is disjoint from the entire source rectangle.
extern prep_fn accelerando_prep64;

// Wrap one unscaled 8 bpc slot, retaining that slot's fallback.
static inline prep_fn *prep_select(prep_fn *fallback, const int16_t *tmp,
                                   ptrdiff_t stride, int w, int h,
                                   int mx, int my) {
    return w == 64 && h == 64 && !mx && !my && stride >= 64 &&
                   !((uintptr_t)tmp & 63)
               ? accelerando_prep64
               : fallback;
}
