/* Clang 23.1.7: --target=aarch64-linux-gnu -O3 -ffreestanding compiler.c
   The flag above each loop selects the schedule. */
.arch armv9-a+sve2
.text

/* -mcpu=generic */
.p2align 6
.global generic
.type generic,%function
generic:
    add x8, x2, #16
    add x9, x1, #16
    add x10, x0, #16
    add x11, x4, #16
    add x12, x3, #16
    mov w13, #4096
1:
    ldp q0, q1, [x9, #-16]
    subs x13, x13, #32
    ldp q2, q6, [x12, #-16]
    add x9, x9, #32
    ldp q3, q7, [x11, #-16]
    add x11, x11, #32
    ldp q4, q5, [x8, #-16]
    add x8, x8, #32
    add x12, x12, #32
    eor v2.16b, v2.16b, v3.16b
    eor v3.16b, v6.16b, v7.16b
    eor v0.16b, v4.16b, v0.16b
    eor v1.16b, v5.16b, v1.16b
    eor v0.16b, v0.16b, v2.16b
    eor v1.16b, v1.16b, v3.16b
    stp q0, q1, [x10, #-16]
    add x10, x10, #32
    b.ne 1b
    ret
.size generic, .-generic

/* -mcpu=neoverse-n1 */
.p2align 6
.global n1
.type n1,%function
n1:
    add x8, x1, #16
    add x9, x0, #16
    add x10, x2, #16
    add x11, x4, #16
    add x12, x3, #16
    mov w13, #4096
    .p2align 5, , 16
1:
    ldp q0, q1, [x8, #-16]
    ldp q2, q3, [x10, #-16]
    ldp q4, q5, [x12, #-16]
    subs x13, x13, #32
    add x8, x8, #32
    add x10, x10, #32
    eor v1.16b, v3.16b, v1.16b
    add x12, x12, #32
    eor v0.16b, v2.16b, v0.16b
    ldp q2, q6, [x11, #-16]
    add x11, x11, #32
    eor v3.16b, v5.16b, v6.16b
    eor v1.16b, v1.16b, v3.16b
    eor v2.16b, v4.16b, v2.16b
    eor v0.16b, v0.16b, v2.16b
    stp q0, q1, [x9, #-16]
    add x9, x9, #32
    b.ne 1b
    ret
.size n1, .-n1

/* -mtune=neoverse-v3 */
.p2align 6
.global tuned
.type tuned,%function
tuned:
    add x8, x1, #32
    add x9, x2, #32
    add x10, x0, #32
    add x11, x3, #32
    add x12, x4, #32
    mov w13, #4096
    .p2align 5, , 16
1:
    ldp q0, q1, [x8, #-32]
    ldp q2, q3, [x8], #64
    subs x13, x13, #64
    ldp q4, q5, [x9, #-32]
    eor v1.16b, v5.16b, v1.16b
    ldp q6, q7, [x9], #64
    ldp q16, q17, [x11, #-32]
    ldp q18, q19, [x11], #64
    eor v3.16b, v7.16b, v3.16b
    eor v0.16b, v4.16b, v0.16b
    ldp q4, q5, [x12, #-32]
    eor v2.16b, v6.16b, v2.16b
    eor v5.16b, v17.16b, v5.16b
    eor v4.16b, v16.16b, v4.16b
    eor v1.16b, v1.16b, v5.16b
    eor v0.16b, v0.16b, v4.16b
    ldp q6, q7, [x12], #64
    eor v6.16b, v18.16b, v6.16b
    eor v7.16b, v19.16b, v7.16b
    eor v2.16b, v2.16b, v6.16b
    eor v3.16b, v3.16b, v7.16b
    stp q0, q1, [x10, #-32]
    stp q2, q3, [x10], #64
    b.ne 1b
    ret
.size tuned, .-tuned

/* -mcpu=neoverse-v2 */
.p2align 6
.global native2
.type native2,%function
native2:
    add x8, x1, #32
    add x9, x2, #32
    add x10, x0, #32
    add x11, x3, #32
    add x12, x4, #32
    mov w13, #4096
    .p2align 5, , 16
1:
    ldp q0, q1, [x8, #-32]
    ldp q4, q5, [x9, #-32]
    ldp q2, q3, [x8], #64
    ldp q6, q7, [x9], #64
    ldp q16, q17, [x12, #-32]
    subs x13, x13, #64
    eor v1.16b, v5.16b, v1.16b
    eor v3.16b, v7.16b, v3.16b
    eor v0.16b, v4.16b, v0.16b
    ldp q4, q5, [x11, #-32]
    eor v2.16b, v6.16b, v2.16b
    eor3 z1.d, z1.d, z5.d, z17.d
    ldp q6, q7, [x11], #64
    eor3 z0.d, z0.d, z4.d, z16.d
    stp q0, q1, [x10, #-32]
    ldp q4, q5, [x12], #64
    eor3 z3.d, z3.d, z7.d, z5.d
    eor3 z2.d, z2.d, z6.d, z4.d
    stp q2, q3, [x10], #64
    b.ne 1b
    ret
.size native2, .-native2

/* -mcpu=neoverse-v3 */
.p2align 6
.global native3
.type native3,%function
native3:
    add x8, x1, #32
    add x9, x2, #32
    add x10, x0, #32
    add x11, x3, #32
    add x12, x4, #32
    mov w13, #4096
    .p2align 5, , 16
1:
    ldp q0, q1, [x8, #-32]
    ldp q2, q3, [x8], #64
    subs x13, x13, #64
    ldp q4, q5, [x9, #-32]
    eor v1.16b, v5.16b, v1.16b
    ldp q6, q7, [x9], #64
    ldp q16, q17, [x11, #-32]
    ldp q18, q19, [x11], #64
    eor v3.16b, v7.16b, v3.16b
    eor v0.16b, v4.16b, v0.16b
    ldp q4, q5, [x12, #-32]
    eor v2.16b, v6.16b, v2.16b
    eor3 z1.d, z1.d, z17.d, z5.d
    eor3 z0.d, z0.d, z16.d, z4.d
    stp q0, q1, [x10, #-32]
    ldp q6, q7, [x12], #64
    eor3 z2.d, z2.d, z18.d, z6.d
    eor3 z3.d, z3.d, z19.d, z7.d
    stp q2, q3, [x10], #64
    b.ne 1b
    ret
.size native3, .-native3
