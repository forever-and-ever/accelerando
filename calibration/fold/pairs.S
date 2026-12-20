/* Two paired loads per group; combine each group before joining it to the sum. */
.text
.macro fold name, op, n
    .p2align 6
    .global \name
    .type \name,%function
\name:
    ldp x1, x2, [x0]
    ldp x3, x4, [x0, #16]
    ldp x5, x6, [x0, #32]
    ldp x7, x8, [x0, #48]
    .if \n >= 12
    ldp x9, x10, [x0, #64]
    ldp x11, x12, [x0, #80]
    .endif
    .if \n == 16
    ldp x13, x14, [x0, #96]
    ldp x15, x16, [x0, #112]
    .endif
    \op x1, x1, x2
    \op x3, x3, x4
    \op x1, x1, x3
    \op x5, x5, x6
    \op x7, x7, x8
    \op x5, x5, x7
    .if \n >= 12
    \op x9, x9, x10
    \op x11, x11, x12
    \op x9, x9, x11
    .endif
    .if \n == 16
    \op x13, x13, x14
    \op x15, x15, x16
    \op x13, x13, x15
    .endif
    .if \n == 8
    \op x0, x1, x5
    .else
    \op x1, x1, x5
    .if \n == 12
    \op x0, x1, x9
    .else
    \op x1, x1, x9
    \op x0, x1, x13
    .endif
    .endif
    ret
    .size \name, .-\name
.endm

fold pair_sum8, add, 8
fold pair_sum12, add, 12
fold pair_sum16, add, 16
fold pair_xor8, eor, 8
fold pair_xor12, eor, 12
fold pair_xor16, eor, 16
.section .note.GNU-stack,"",%progbits
