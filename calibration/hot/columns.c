/* Give the compiler both the length and the column order of the kernel.
   The base alignment applies to all three arguments. */
typedef unsigned char block __attribute__((vector_size(16)));

// clang-format off
#define tile(j)                                                                \
  out[i + 2 * (j)] = combine(a[i + 2 * (j)], b[i + 2 * (j)]);                \
  out[i + 2 * (j) + 1] = combine(a[i + 2 * (j) + 1], b[i + 2 * (j) + 1])

#define columns(op)                                                            \
  __attribute__((aligned(64)))                                                \
  void columns_##op(block *restrict out, const block *a, const block *b) {    \
    for (unsigned i = 0; i < 512; i += 32) {                                  \
      tile(0); tile(4); tile(8); tile(12);                                    \
      tile(1); tile(5); tile(9); tile(13);                                    \
      tile(2); tile(6); tile(10); tile(14);                                   \
      tile(3); tile(7); tile(11); tile(15);                                   \
    }                                                                          \
  }

#define combine(a,b) ((a) & (b))
columns(and)
#undef combine
#define combine(a,b) ((a) | (b))
columns(or)
#undef combine
#define combine(a,b) ((a) ^ (b))
columns(xor)
#undef combine
#define combine(a,b) ((a) & ~(b))
columns(andnot)
#undef combine
