#ifndef ACCELERANDO_WORDS_H
#define ACCELERANDO_WORDS_H
#include <stdint.h>

/* Linux AArch64. Read exactly N aligned uint64_t words. Sums wrap. */
#ifdef __cplusplus
extern "C" {
#endif
uint64_t accelerando_sum8(const uint64_t *p);
uint64_t accelerando_sum12(const uint64_t *p);
uint64_t accelerando_sum16(const uint64_t *p);
uint64_t accelerando_xor8(const uint64_t *p);
uint64_t accelerando_xor12(const uint64_t *p);
uint64_t accelerando_xor16(const uint64_t *p);
#ifdef __cplusplus
}
#endif
#endif
