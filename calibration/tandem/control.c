typedef unsigned char byte;

__attribute__((aligned(64))) void plain(byte *restrict dst, const byte *a,
                                        const byte *b) {
  for (unsigned i = 0; i < 512; ++i)
    dst[i] = a[i] ^ b[i];
}

__attribute__((aligned(64))) void unrolled(byte *restrict dst, const byte *a,
                                           const byte *b) {
#pragma clang loop unroll(full)
  for (unsigned i = 0; i < 512; ++i)
    dst[i] = a[i] ^ b[i];
}
