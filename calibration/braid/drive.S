// (fn, destination, even, odd, calls); positive and even.
.text
.p2align 6
.global call_many
.type call_many,%function
call_many:
    stp x29,x30,[sp,#-64]!
    mov x29,sp
    stp x19,x20,[sp,#16]
    stp x21,x22,[sp,#32]
    str x23,[sp,#48]
    mov x19,x0
    mov x20,x1
    mov x21,x2
    mov x22,x3
    mov x23,x4
1:
    mov x0,x20
    ldp q0,q1,[x21]
    blr x19
    mov x0,x20
    ldp q0,q1,[x22]
    blr x19
    subs x23,x23,#2
    b.ne 1b
    ldr x23,[sp,#48]
    ldp x21,x22,[sp,#32]
    ldp x19,x20,[sp,#16]
    ldp x29,x30,[sp],#64
    ret
.size call_many,.-call_many
.section .note.GNU-stack,"",%progbits
