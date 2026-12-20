/* All pair loads are 16-byte aligned, even on a pointer offset by 8. */
.text
.macro singles a, b, base, odd
    .if \odd
    ldr \a, [x0, #(\base + 24)]
    ldr \b, [x0, #\base]
    .else
    ldr \a, [x0, #\base]
    ldr \b, [x0, #(\base + 8)]
    .endif
.endm
.macro pair a, b, base, odd
    ldp \a, \b, [x0, #(\base + 16 - 8 * \odd)]
.endm
.macro group a, b, c, d, base, odd
    singles \a, \b, \base, \odd
    pair \c, \d, \base, \odd
.endm

.macro words8 op, odd
    group x4, x12, x14, x8, 0, \odd
    singles x10, x11, 32, \odd
    \op x12, x12, x14
    pair x15, x7, 32, \odd
    \op x8, x8, x4
    \op x11, x11, x8
    \op x12, x12, x15
    \op x7, x7, x10
    \op x11, x11, x12
    \op x0, x7, x11
    ret
.endm

.macro words12 op, odd
    group x1, x2, x3, x4, 0, \odd
    group x5, x6, x7, x8, 32, \odd
    group x9, x10, x11, x12, 64, \odd
    \op x2, x2, x3
    \op x1, x1, x4
    \op x5, x5, x1
    \op x6, x6, x7
    \op x8, x8, x2
    \op x6, x6, x11
    \op x10, x10, x9
    \op x12, x12, x5
    \op x8, x8, x10
    \op x12, x12, x6
    \op x0, x12, x8
    ret
.endm

.macro words16 op, odd
    group x1, x2, x3, x4, 0, \odd
    group x5, x6, x7, x8, 32, \odd
    group x9, x10, x11, x12, 64, \odd
    \op x3, x3, x1
    \op x4, x4, x2
    singles x13, x14, 96, \odd
    \op x8, x8, x3
    pair x15, x16, 96, \odd
    \op x4, x4, x5
    \op x7, x7, x6
    \op x9, x9, x4
    \op x10, x10, x12
    \op x8, x8, x11
    \op x15, x15, x10
    \op x13, x13, x7
    \op x9, x9, x14
    \op x8, x8, x16
    \op x15, x15, x13
    \op x8, x8, x9
    \op x0, x15, x8
    ret
.endm

.macro fold name, op, n
    .p2align 6
    .global \name
    .type \name,%function
\name:
    tbnz w0, #3, 1f
    words\n \op, 0
    .p2align 4
1:
    words\n \op, 1
    .size \name, .-\name
.endm
fold accelerando_sum8, add, 8
fold accelerando_sum12, add, 12
fold accelerando_sum16, add, 16
fold accelerando_xor8, eor, 8
fold accelerando_xor12, eor, 12
fold accelerando_xor16, eor, 16
.section .note.GNU-stack,"",%progbits
