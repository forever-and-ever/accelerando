#ifndef ACCELERANDO_HOT_H
#define ACCELERANDO_HOT_H

/* Linux AArch64, Advanced SIMD. All three buffers are 8192 bytes,
 * aligned to 16. dst can equal an input but cannot partially overlap
 * one. Inputs may overlap. Prefer 64-byte alignment for speed. */
#ifdef __cplusplus
extern "C" {
#endif

typedef void accelerando_hot_mask(void *dst, const void *a, const void *b);
extern accelerando_hot_mask accelerando_hot_and_8192, accelerando_hot_or_8192,
    accelerando_hot_xor_8192, accelerando_hot_andnot_8192;

#ifdef __cplusplus
}
#endif
#endif
