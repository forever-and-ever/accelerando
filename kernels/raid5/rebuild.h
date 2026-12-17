#ifndef RAID5_REBUILD_H
#define RAID5_REBUILD_H

/* System V AMD64 with AVX2 or AAPCS64 with Advanced SIMD.
   Five disjoint 4096-byte pages aligned to 4096.
   Overwrite out with the bytewise XOR of a, b, c and d. */
void rebuild(unsigned char *out, const unsigned char *a, const unsigned char *b,
             const unsigned char *c, const unsigned char *d);

#endif
