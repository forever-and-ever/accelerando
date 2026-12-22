/* Compile separately for Neoverse V3. No alias, padding or alignment
   assumption stronger than the Rust slices. */
#include <arm_neon.h>
#include <arm_sve.h>

#define CAST(tag, S, D)                                                        \
  void clang_##tag(const void *restrict src, unsigned long count,              \
                   void *restrict dst) {                                       \
    const S *in = src;                                                         \
    D *out = dst;                                                              \
    for (unsigned long j = 0; j < count; ++j)                                  \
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

void neon(const void *restrict src, unsigned long n, void *restrict dst) {
  const uint8_t *p = src;
  uint16_t *q = dst;
  unsigned long i = 0;
  for (; i + 16 <= n; i += 16) {
    uint8x16_t v = vld1q_u8(p + i);
    vst1q_u16(q + i, vmovl_u8(vget_low_u8(v)));
    vst1q_u16(q + i + 8, vmovl_high_u8(v));
  }
  for (; i < n; ++i)
    q[i] = p[i];
}

void scalable(const void *restrict src, unsigned long n, void *restrict dst) {
  const uint8_t *p = src;
  uint16_t *q = dst;
  for (unsigned long i = 0; i < n; i += svcnth()) {
    svbool_t pg = svwhilelt_b16_u64(i, n);
    svst1_u16(pg, q + i, svld1ub_u16(pg, p + i));
  }
}
