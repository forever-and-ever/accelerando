#ifndef ACCELERANDO_MASK_H
#define ACCELERANDO_MASK_H

#include "size.h"

/* Linux AArch64, Advanced SIMD. Each pointer names ACCELERANDO_MASK_BYTES
 * bytes aligned to 16. The destination may equal either input, but may
 * not partially overlap one. The inputs may overlap arbitrarily. */
#ifdef __cplusplus
extern "C" {
#endif

typedef void accelerando_mask(void *dst, const void *a, const void *b);
#define ACCELERANDO_DECLARE(n)                                                 \
  extern accelerando_mask accelerando_and_##n, accelerando_or_##n,             \
      accelerando_xor_##n, accelerando_andnot_##n
#define ACCELERANDO_APPLY(n) ACCELERANDO_DECLARE(n)
ACCELERANDO_APPLY(ACCELERANDO_MASK_BYTES);
#undef ACCELERANDO_APPLY
#undef ACCELERANDO_DECLARE

#ifdef __cplusplus
}
#endif
#endif
