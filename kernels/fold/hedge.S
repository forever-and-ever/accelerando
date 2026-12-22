/* Same addresses, different final trees. */
.text

.macro group a, b, c, d, k, odd
    ldr \a, [x0, #\k]
    ldp \b, \c, [x0, #(\k + 16 - 8*\odd)]
    ldr \d, [x0, #(\k + 8 + 16*\odd)]
.endm

.macro rake op
    \op x3, x3, x1
    \op x4, x4, x2
    \op x3, x3, x7
    \op x4, x4, x5
    \op x6, x6, x8
    \op x10, x10, x12
    \op x3, x3, x11
    \op x4, x4, x6
    \op x9, x9, x16
    \op x13, x13, x3
    \op x14, x14, x10
    \op x15, x15, x4
    \op x13, x13, x9
    \op x15, x15, x14
    \op x0, x13, x15
.endm

.macro brace op
    \op x1, x1, x3
    \op x2, x2, x4
    \op x8, x8, x5
    \op x1, x1, x2
    \op x9, x9, x8
    \op x6, x6, x7
    \op x11, x11, x12
    \op x10, x10, x1
    \op x9, x9, x6
    \op x10, x10, x13
    \op x14, x14, x9
    \op x15, x15, x11
    \op x15, x15, x14
    \op x16, x16, x10
    \op x0, x16, x15
.endm

.macro reduce tree, op, odd
    group x1,  x2,  x3,  x4,   0, \odd
    group x5,  x6,  x7,  x8,  32, \odd
    group x9,  x10, x11, x12, 64, \odd
    group x13, x14, x15, x16, 96, \odd
    \tree \op
    ret
.endm

.macro entry name, tree, op
    .p2align 6
    .global \name
    .type \name,%function
\name:
    tbnz w0, #3, 1f
    reduce \tree, \op, 0
    .p2align 4
1:
    reduce \tree, \op, 1
    .size \name, .-\name
.endm

entry accelerando_rake_sum16,  rake,  add
entry accelerando_rake_xor16,  rake,  eor
entry accelerando_brace_sum16, brace, add
entry accelerando_brace_xor16, brace, eor
.section .note.GNU-stack,"",%progbits
