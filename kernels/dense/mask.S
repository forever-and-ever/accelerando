/* One iteration sweeps four columns of a 4 × 128-byte panel.
   Read A two pairs ahead of B and issue stores eight pairs behind. */
#include "size.h"

.text
.macro mask name, logic, size
    .p2align 6
    .global accelerando_\name\()_\size
    .type accelerando_\name\()_\size,%function
accelerando_\name\()_\size:
    movz x3, #(\size / 512)
1:
    ldp q0, q1, [x1]
    ldp q2, q3, [x1, #128]
    ldp q4, q5, [x1, #256]
    ldp q6, q7, [x2]
    \logic v0.16b, v0.16b, v6.16b
    \logic v1.16b, v1.16b, v7.16b
    ldp q6, q7, [x1, #384]
    ldp q16, q17, [x2, #128]
    \logic v2.16b, v2.16b, v16.16b
    \logic v3.16b, v3.16b, v17.16b
    ldp q16, q17, [x1, #32]
    ldp q18, q19, [x2, #256]
    \logic v4.16b, v4.16b, v18.16b
    \logic v5.16b, v5.16b, v19.16b
    ldp q18, q19, [x1, #160]
    ldp q20, q21, [x2, #384]
    \logic v6.16b, v6.16b, v20.16b
    \logic v7.16b, v7.16b, v21.16b
    ldp q20, q21, [x1, #288]
    ldp q22, q23, [x2, #32]
    \logic v16.16b, v16.16b, v22.16b
    \logic v17.16b, v17.16b, v23.16b
    ldp q22, q23, [x1, #416]
    ldp q24, q25, [x2, #160]
    \logic v18.16b, v18.16b, v24.16b
    \logic v19.16b, v19.16b, v25.16b
    ldp q24, q25, [x1, #64]
    ldp q26, q27, [x2, #288]
    \logic v20.16b, v20.16b, v26.16b
    \logic v21.16b, v21.16b, v27.16b
    ldp q26, q27, [x1, #192]
    ldp q28, q29, [x2, #416]
    \logic v22.16b, v22.16b, v28.16b
    \logic v23.16b, v23.16b, v29.16b
    ldp q28, q29, [x1, #320]
    ldp q30, q31, [x2, #64]
    \logic v24.16b, v24.16b, v30.16b
    \logic v25.16b, v25.16b, v31.16b
    stp q0, q1, [x0]
    ldp q0, q1, [x1, #448]
    ldp q30, q31, [x2, #192]
    \logic v26.16b, v26.16b, v30.16b
    \logic v27.16b, v27.16b, v31.16b
    stp q2, q3, [x0, #128]
    ldp q2, q3, [x1, #96]
    ldp q30, q31, [x2, #320]
    \logic v28.16b, v28.16b, v30.16b
    \logic v29.16b, v29.16b, v31.16b
    stp q4, q5, [x0, #256]
    ldp q4, q5, [x1, #224]
    ldp q30, q31, [x2, #448]
    \logic v0.16b, v0.16b, v30.16b
    \logic v1.16b, v1.16b, v31.16b
    stp q6, q7, [x0, #384]
    ldp q6, q7, [x1, #352]
    ldp q30, q31, [x2, #96]
    \logic v2.16b, v2.16b, v30.16b
    \logic v3.16b, v3.16b, v31.16b
    stp q16, q17, [x0, #32]
    ldp q16, q17, [x1, #480]
    ldp q30, q31, [x2, #224]
    \logic v4.16b, v4.16b, v30.16b
    \logic v5.16b, v5.16b, v31.16b
    stp q18, q19, [x0, #160]
    ldp q18, q19, [x2, #352]
    \logic v6.16b, v6.16b, v18.16b
    \logic v7.16b, v7.16b, v19.16b
    stp q20, q21, [x0, #288]
    ldp q20, q21, [x2, #480]
    \logic v16.16b, v16.16b, v20.16b
    \logic v17.16b, v17.16b, v21.16b
    stp q22, q23, [x0, #416]
    stp q24, q25, [x0, #64]
    stp q26, q27, [x0, #192]
    stp q28, q29, [x0, #320]
    stp q0, q1, [x0, #448]
    stp q2, q3, [x0, #96]
    stp q4, q5, [x0, #224]
    stp q6, q7, [x0, #352]
    stp q16, q17, [x0, #480]
    add x1, x1, #512
    add x2, x2, #512
    add x0, x0, #512
    subs x3, x3, #1
    b.ne 1b
    ret
    .size accelerando_\name\()_\size, .-accelerando_\name\()_\size
.endm

mask xor, eor, ACCELERANDO_MASK_BYTES
mask and, and, ACCELERANDO_MASK_BYTES
mask or, orr, ACCELERANDO_MASK_BYTES
mask andnot, bic, ACCELERANDO_MASK_BYTES

.section .note.GNU-stack,"",%progbits
