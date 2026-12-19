typedef unsigned char byte;

void compiled(byte *restrict out, const byte *a, const byte *b,
              const byte *c, const byte *d) {
  for (unsigned i = 0; i < 4096; i++)
    out[i] = a[i] ^ b[i] ^ c[i] ^ d[i];
}
