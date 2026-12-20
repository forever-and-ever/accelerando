/* AAPCS64: x0 = 14 native words. The extra read into x17 is deliberate. */
.text

.macro prime op
    ldr x1, [x0, #0]
    ldp x2, x3, [x0, #64]
    ldr x4, [x0, #16]
    ldr x5, [x0, #40]
    ldr x6, [x0, #8]
    ldp x7, x8, [x0, #48]
    ldp x9, x10, [x0, #96]
    ldr x17, [x0, #0]
    ldr x11, [x0, #24]
    ldr x12, [x0, #32]
    ldp x13, x14, [x0, #80]
    \op x1, x1, x3
    \op x2, x2, x8
    \op x1, x1, x6
    \op x7, x7, x4
    \op x9, x9, x2
    \op x1, x1, x11
    \op x10, x10, x7
    \op x5, x5, x1
    \op x9, x9, x13
    \op x12, x12, x14
    \op x12, x12, x5
    \op x9, x9, x10
    \op x0, x12, x9
.endm

.macro trim0 op
    ldr x1, [x0, #64]
    ldr x2, [x0, #72]
    ldp x3, x4, [x0, #0]
    ldr x5, [x0, #80]
    ldp x6, x7, [x0, #16]
    ldr x8, [x0, #88]
    ldr x9, [x0, #96]
    ldp x10, x11, [x0, #32]
    ldr x12, [x0, #104]
    ldp x13, x14, [x0, #48]
    \op x4, x4, x3
    \op x1, x1, x2
    \op x4, x4, x6
    \op x7, x7, x5
    \op x4, x4, x1
    \op x11, x11, x7
    \op x10, x10, x9
    \op x4, x4, x10
    \op x8, x8, x13
    \op x14, x14, x11
    \op x4, x4, x14
    \op x8, x8, x12
    \op x0, x4, x8
.endm

.macro trim1 op
    ldp x1, x2, [x0, #0]
    ldr x3, [x0, #16]
    ldr x4, [x0, #24]
    ldr x5, [x0, #48]
    ldr x6, [x0, #56]
    ldp x7, x8, [x0, #32]
    ldr x9, [x0, #80]
    ldr x10, [x0, #88]
    ldp x11, x12, [x0, #64]
    ldp x13, x14, [x0, #96]
    \op x2, x2, x4
    \op x1, x1, x3
    \op x7, x7, x6
    \op x8, x8, x2
    \op x10, x10, x12
    \op x8, x8, x11
    \op x1, x1, x7
    \op x13, x13, x10
    \op x1, x1, x5
    \op x14, x14, x8
    \op x1, x1, x13
    \op x9, x9, x14
    \op x0, x1, x9
.endm

.macro trim2 op
    ldr x1, [x0, #16]
    ldp x2, x3, [x0, #0]
    ldr x4, [x0, #24]
    ldr x5, [x0, #48]
    ldr x6, [x0, #56]
    ldp x7, x8, [x0, #32]
    ldp x9, x10, [x0, #64]
    ldr x11, [x0, #80]
    ldr x12, [x0, #88]
    ldp x13, x14, [x0, #96]
    \op x1, x1, x2
    \op x3, x3, x6
    \op x8, x8, x4
    \op x7, x7, x1
    \op x7, x7, x12
    \op x10, x10, x8
    \op x9, x9, x3
    \op x14, x14, x9
    \op x13, x13, x10
    \op x5, x5, x7
    \op x11, x11, x14
    \op x13, x13, x5
    \op x0, x13, x11
.endm

.macro hush op
    ldr x1, [x0, #48]
    ldr x2, [x0, #56]
    ldp x3, x4, [x0, #64]
    ldp x5, x6, [x0, #32]
    ldr x7, [x0, #16]
    ldr x8, [x0, #8]
    ldr x9, [x0, #96]
    ldr x10, [x0, #104]
    ldr x11, [x0, #24]
    ldr x12, [x0, #0]
    ldp x13, x14, [x0, #80]
    \op x3, x3, x2
    \op x5, x5, x4
    \op x3, x3, x6
    \op x9, x9, x8
    \op x10, x10, x5
    \op x3, x3, x1
    \op x14, x14, x3
    \op x9, x9, x11
    \op x10, x10, x7
    \op x13, x13, x12
    \op x14, x14, x10
    \op x13, x13, x9
    \op x0, x14, x13
.endm

.macro jam op
    ldp x1, x2, [x0, #0]
    ldp x3, x4, [x0, #96]
    ldp x5, x6, [x0, #16]
    ldr x7, [x0, #72]
    ldr x8, [x0, #88]
    ldp x9, x10, [x0, #48]
    ldr x11, [x0, #80]
    ldr x12, [x0, #64]
    ldr x13, [x0, #40]
    ldr x14, [x0, #32]
    \op x8, x8, x9
    \op x3, x3, x10
    \op x11, x11, x12
    \op x1, x1, x5
    \op x2, x2, x6
    \op x8, x8, x4
    \op x2, x2, x7
    \op x1, x1, x3
    \op x11, x11, x13
    \op x14, x14, x8
    \op x14, x14, x2
    \op x1, x1, x11
    \op x0, x1, x14
.endm

.macro emit name, op, tree
    .p2align 6
    .global \name
    .type \name, %function
\name:
    \tree \op
    ret
    .size \name, .-\name
.endm

emit accelerando_prime_sum14, add, prime
emit accelerando_prime_xor14, eor, prime
emit accelerando_trim0_sum14, add, trim0
emit accelerando_trim0_xor14, eor, trim0
emit accelerando_trim1_sum14, add, trim1
emit accelerando_trim1_xor14, eor, trim1
emit accelerando_trim2_sum14, add, trim2
emit accelerando_trim2_xor14, eor, trim2
emit accelerando_hush_sum14, add, hush
emit accelerando_hush_xor14, eor, hush
emit accelerando_jam_sum14, add, jam
emit accelerando_jam_xor14, eor, jam

.section .note.GNU-stack,"",%progbits
