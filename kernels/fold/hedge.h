#ifndef ACCELERANDO_HEDGE_H
#define ACCELERANDO_HEDGE_H
#include <stdint.h>

/* Linux AArch64. Read 16 aligned uint64_t words. Sums wrap. */
#ifdef __cplusplus
extern "C" {
#endif
uint64_t accelerando_rake_sum16(const uint64_t *p);
uint64_t accelerando_rake_xor16(const uint64_t *p);
uint64_t accelerando_brace_sum16(const uint64_t *p);
uint64_t accelerando_brace_xor16(const uint64_t *p);
#ifdef __cplusplus
}
#endif
#endif
