/* Every result in X0 is the next address unless independent is set. */
.text
.macro caller fn, independent
    .p2align 6
    .global call_\independent\()_\fn
    .type call_\independent\()_\fn,%function
call_\independent\()_\fn:
    stp x29, x30, [sp, #-32]!
    stp x19, x20, [sp, #16]
    mov x19, x0
    mov x20, x1
1:
    .if \independent
    mov x0, x19
    .endif
    bl \fn
    subs x20, x20, #1
    b.ne 1b
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #32
    ret
    .size call_\independent\()_\fn,.-call_\independent\()_\fn
.endm
#include "functions.inc"
.section .note.GNU-stack,"",%progbits
