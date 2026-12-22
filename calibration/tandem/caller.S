/* X3 counts calls. X4 selects the allowed bits of a block offset. */
.text
.macro caller fn, mode
    .p2align 6
    .global call_\mode\()_\fn
    .type call_\mode\()_\fn,%function
call_\mode\()_\fn:
    stp x29, x30, [sp, #-80]!
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    str x25, [sp, #64]
    mov x19, x0
    mov x20, x1
    mov x21, x2
    mov x22, x3
    mov x23, #0
    mov x24, x4
1:
.if \mode
    add x25, x19, x23
    add x1, x20, x23
    add x2, x21, x23
    mov x0, x25
.else
    mov x0, x19
    mov x1, x20
    mov x2, x21
.endif
    bl \fn
.if \mode
  .if \mode == 1
    add x23, x23, #WIDTH
  .else
    ldr x23, [x25, #(WIDTH - 8)]
  .endif
    and x23, x23, x24
.endif
    subs x22, x22, #1
    b.ne 1b
    ldr x25, [sp, #64]
    ldp x23, x24, [sp, #48]
    ldp x21, x22, [sp, #32]
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #80
    ret
    .size call_\mode\()_\fn, .-call_\mode\()_\fn
.endm
#include "functions.inc"
.section .note.GNU-stack,"",%progbits
