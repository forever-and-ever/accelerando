/* x3 = calls. The streaming caller advances by 8192 bytes and wraps
   using x4, a mask on the byte offset. No counters in the timed path. */
.text
.macro caller fn, stream
    .p2align 6
    .global call_\stream\()_\fn
    .type call_\stream\()_\fn,%function
call_\stream\()_\fn:
    stp x29, x30, [sp, #-64]!
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    mov x19, x0
    mov x20, x1
    mov x21, x2
    mov x22, x3
.if \stream
    stp x23, x24, [sp, #48]
    mov x23, #0
    mov x24, x4
.endif
1:
.if \stream
    add x0, x19, x23
    add x1, x20, x23
    add x2, x21, x23
.else
    mov x0, x19
    mov x1, x20
    mov x2, x21
.endif
    bl \fn
.if \stream
    add x23, x23, #8192
    and x23, x23, x24
.endif
    subs x22, x22, #1
    b.ne 1b
.if \stream
    ldp x23, x24, [sp, #48]
.endif
    ldp x21, x22, [sp, #32]
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #64
    ret
    .size call_\stream\()_\fn, .-call_\stream\()_\fn
.endm
#include "functions.inc"
.section .note.GNU-stack,"",%progbits
