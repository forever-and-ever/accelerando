#ifndef ACCELERANDO_XOR256_H
#define ACCELERANDO_XOR256_H
/* AArch64 Linux. Each span is 32 bytes, aligned to 16. Only the inputs may overlap. */
typedef void xor256_fn(unsigned char *dst, const unsigned char *a, const unsigned char *b);
extern xor256_fn xor256_scalar, xor256_split, xor256_mixed, xor256_neon;
#endif
