// (fn, even, odd, count, destination, calls); calls divisible by 8.
.text
.macro series name, pace
.p2align 6
.global \name
.type \name,%function
\name:
    stp x29,x30,[sp,#-64]!
    mov x29,sp
    stp x19,x20,[sp,#16]
    stp x21,x22,[sp,#32]
    stp x23,x24,[sp,#48]
    mov x19,x0
    mov x20,x1
    mov x21,x2
    mov x22,x3
    mov x23,x4
    mov x24,x5
1:
    mov x0,x20
    mov x1,x22
    mov x2,x23
    blr x19
    mov x0,x21
    mov x1,x22
    mov x2,x23
    blr x19
.if \pace > 0
    tst x24,#7
    b.ne 2f
    isb
    mov x10,x24
    .rept \pace
    add x10,x10,#1
    .endr
    isb
2:
.endif
    subs x24,x24,#2
    b.ne 1b
    ldp x23,x24,[sp,#48]
    ldp x21,x22,[sp,#32]
    ldp x19,x20,[sp,#16]
    ldp x29,x30,[sp],#64
    ret
.size \name,.-\name
.endm

series relay,0
series rest16,16
series rest32,32
series rest64,64
series rest96,96
series rest128,128
series rest192,192
series rest256,256
series rest512,512

// A scalar dependency chain, also used for the conditioning gap.
.p2align 6
.global chain
.type chain,%function
chain:
    mov x1,#32
1:
    .rept 128
    add x0,x0,#1
    .endr
    subs x1,x1,#1
    b.ne 1b
    ret
.size chain,.-chain

// Alternate payload assembly for the Latin-1 -> UTF-16 conversion.
.p2align 6
.global scatter
.type scatter,%function
scatter:
    movi v1.16b,#0
1:
    .rept 8
    ldr q0,[x0],#16
    st2 {v0.16b,v1.16b},[x2],#32
    .endr
    subs x1,x1,#128
    b.ne 1b
    ret
.size scatter,.-scatter

.p2align 6
.global weave
.type weave,%function
weave:
    movi v1.16b,#0
    movi v3.16b,#0
1:
    .rept 4
    ld2 {v4.16b,v5.16b},[x0],#32
    mov v0.16b,v4.16b
    mov v2.16b,v5.16b
    st4 {v0.16b,v1.16b,v2.16b,v3.16b},[x2],#64
    .endr
    subs x1,x1,#128
    b.ne 1b
    ret
.size weave,.-weave
.section .note.GNU-stack,"",%progbits
