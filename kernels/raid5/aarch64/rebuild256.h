#ifndef ACCELERANDO_REBUILD256_H
#define ACCELERANDO_REBUILD256_H

/* AAPCS64, Advanced SIMD. Five disjoint 4096-byte pages aligned to 4096.
   Overwrite out with the bytewise XOR of a, b, c and d. */
void rebuild256(unsigned char *out, const unsigned char *a,
                const unsigned char *b, const unsigned char *c,
                const unsigned char *d);

#endif
