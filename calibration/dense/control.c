/* Separate translation unit, no LTO. Only the destination is restricted. */
typedef unsigned char byte;
typedef unsigned long word __attribute__((may_alias));

// clang-format off
#define run(method, type, pragma, op, expr)                                   \
  __attribute__((aligned(64)))                                                \
  void method##_##op(type *restrict out, const type *a, const type *b) {      \
    pragma                                                                    \
    for (unsigned i = 0; i < 8192 / sizeof(type); ++i)                       \
      out[i] = (expr);                                                        \
  }

#define versions(op, expr)                                                    \
  run(plain, byte, , op, expr)                                                \
  run(words, word, , op, expr)                                                \
  run(by8, word, _Pragma("clang loop interleave_count(8)"), op, expr)        \
  run(by16, word, _Pragma("clang loop interleave_count(16)"), op, expr)      \
  run(twice, word, _Pragma("clang loop interleave_count(16) unroll_count(2)"), op, expr)

versions(and, a[i] & b[i])
versions(or, a[i] | b[i])
versions(xor, a[i] ^ b[i])
versions(andnot, a[i] & ~b[i])
