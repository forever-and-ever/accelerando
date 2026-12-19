#ifndef ACCELERANDO_JSON_SCAN_H
#define ACCELERANDO_JSON_SCAN_H

#include <stddef.h>
#include <stdint.h>

/* Linux x86-64, AVX2, BMI2, AVX-512BW + VL. 0 <= n <= INT64_MAX.
   No alignment or padding. Empty slices require no readable memory.
   Return the first offset of a control byte (<32), '"' or '\\', else n. */
size_t accelerando_json_prefix(const uint8_t *bytes, size_t n);

#endif
