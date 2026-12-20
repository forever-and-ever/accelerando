/* Shift left 13, right 7, left 17 in a 64-bit xorshift generator.
   Seed one leaves the three pointers unchanged on the first call. */
.text
.macro shuffle fn
    .p2align 6
    .global mix_\fn
    .type mix_\fn,%function
mix_\fn:
    stp x29, x30, [sp, #-64]!
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    str x23, [sp, #48]
    mov x19, x0
    mov x20, x1
    mov x21, x2
    mov x22, x3
    mov x23, #1
1:
    and x0, x23, #64
    and x1, x23, #128
    and x2, x23, #256
    eor x0, x19, x0
    eor x1, x20, x1, lsr #1
    eor x2, x21, x2, lsr #2
    bl \fn
    eor x23, x23, x23, lsl #13
    eor x23, x23, x23, lsr #7
    eor x23, x23, x23, lsl #17
    subs x22, x22, #1
    b.ne 1b
    ldr x23, [sp, #48]
    ldp x21, x22, [sp, #32]
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #64
    ret
    .size mix_\fn,.-mix_\fn
.endm
#include "shuffle.inc"
.section .note.GNU-stack,"",%progbits
