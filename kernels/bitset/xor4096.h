#ifndef ACCELERANDO_XOR4096_H
#define ACCELERANDO_XOR4096_H
/* Linux AArch64. 512 bytes per span, aligned to 16; dst disjoint from a and b. */
#ifdef __cplusplus
extern "C"
#endif
void accelerando_xor4096(unsigned char *dst, const unsigned char *a,
                         const unsigned char *b);
#endif
