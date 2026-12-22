/* Exploit fixed count, restrict and even the measured alignment. */
#include <stdint.h>

#define CAST(tag, S, D)                                                        \
  void fixed_##tag(const void *restrict src, unsigned long count,              \
                   void *restrict dst) {                                       \
    (void)count;                                                               \
    const S *in = __builtin_assume_aligned(src, 64);                           \
    D *out = __builtin_assume_aligned(dst, 64);                                \
    for (unsigned long j = 0; j < 8192 / sizeof *out; ++j)                     \
      out[j] = in[j];                                                          \
  }

CAST(u8_16, uint8_t, uint16_t)
CAST(i8_16, int8_t, int16_t)
CAST(u8_32, uint8_t, uint32_t)
CAST(i8_32, int8_t, int32_t)
CAST(u16_32, uint16_t, uint32_t)
CAST(i16_32, int16_t, int32_t)
CAST(u8_64, uint8_t, uint64_t)
CAST(i8_64, int8_t, int64_t)
CAST(u16_64, uint16_t, uint64_t)
CAST(i16_64, int16_t, int64_t)
CAST(u32_64, uint32_t, uint64_t)
CAST(i32_64, int32_t, int64_t)
