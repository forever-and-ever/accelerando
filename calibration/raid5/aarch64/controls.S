.text
.macro begin name, stride
.p2align 6
.global \name
.type \name,%function
\name:
    mov x5, #(4096 / \stride)
1:
.endm

.macro finish name, stride, pieces=1
    .rept \pieces
    .irp reg, x0, x1, x2, x3, x4
    add \reg, \reg, #(\stride / \pieces)
    .endr
    .endr
    subs x5, x5, #1
    b.ne 1b
    ret
.size \name, .-\name
.endm

.macro loads off
    ldp q0, q1, [x1, #\off]
    ldp q2, q3, [x2, #\off]
    ldp q4, q5, [x3, #\off]
    ldp q6, q7, [x4, #\off]
.endm

.macro fold off, tree=0
    eor v0.16b, v0.16b, v2.16b
    eor v1.16b, v1.16b, v3.16b
    .if \tree
    eor v4.16b, v4.16b, v6.16b
    eor v5.16b, v5.16b, v7.16b
    eor v0.16b, v0.16b, v4.16b
    eor v1.16b, v1.16b, v5.16b
    .else
    eor v0.16b, v0.16b, v4.16b
    eor v1.16b, v1.16b, v5.16b
    eor v0.16b, v0.16b, v6.16b
    eor v1.16b, v1.16b, v7.16b
    .endif
    stp q0, q1, [x0, #\off]
.endm

begin pair32, 32
    loads 0
    fold 0
finish pair32, 32

begin pair128, 128
    .irp off, 0, 32, 64, 96
    loads \off
    fold \off
    .endr
finish pair128, 128

begin tree64, 64
    .irp off, 0, 32
    loads \off
    fold \off, 1
    .endr
finish tree64, 64

begin staged64, 64
    loads 0
    ldp q16, q17, [x1, #32]
    ldp q18, q19, [x2, #32]
    ldp q20, q21, [x3, #32]
    ldp q22, q23, [x4, #32]
    fold 0
    eor v16.16b, v16.16b, v18.16b
    eor v17.16b, v17.16b, v19.16b
    eor v16.16b, v16.16b, v20.16b
    eor v17.16b, v17.16b, v21.16b
    eor v16.16b, v16.16b, v22.16b
    eor v17.16b, v17.16b, v23.16b
    stp q16, q17, [x0, #32]
finish staged64, 64

.macro single name, stride
begin \name, \stride
    .set off, 0
    .rept (\stride / 16)
    ldr q0, [x1, #off]
    ldr q1, [x2, #off]
    ldr q2, [x3, #off]
    ldr q3, [x4, #off]
    eor v0.16b, v0.16b, v1.16b
    eor v0.16b, v0.16b, v2.16b
    eor v0.16b, v0.16b, v3.16b
    str q0, [x0, #off]
    .set off, off+16
    .endr
finish \name, \stride
.endm
single single16, 16
single single64, 64
single single128, 128

begin narrow8, 8
    ldr d0, [x1]
    ldr d1, [x2]
    ldr d2, [x3]
    ldr d3, [x4]
    eor v0.8b, v0.8b, v1.8b
    eor v0.8b, v0.8b, v2.8b
    eor v0.8b, v0.8b, v3.8b
    str d0, [x0]
finish narrow8, 8

begin steps, 32
    loads 0
    fold 0
finish steps, 32, 4

/* The previous output enters twice and cancels. */
begin carry, 16
    ldr q0, [x1]
    ldr q1, [x2]
    ldr q2, [x3]
    ldr q3, [x4]
    eor v0.16b, v0.16b, v24.16b
    eor v0.16b, v0.16b, v1.16b
    eor v0.16b, v0.16b, v2.16b
    eor v0.16b, v0.16b, v3.16b
    eor v24.16b, v0.16b, v24.16b
    str q24, [x0]
finish carry, 16
.section .note.GNU-stack,"",%progbits
