/* Independent scalar source for the same interface. */
void xor256_stock(unsigned char *restrict dst,
                  const unsigned char *a, const unsigned char *b) {
  for (int i = 0; i < 32; ++i)
    dst[i] = a[i] ^ b[i];
}
