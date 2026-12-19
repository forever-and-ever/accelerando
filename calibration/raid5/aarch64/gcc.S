/* GCC 16.2.0: aarch64-linux-gnu-gcc -ffreestanding -S compiler.c
   Clang 23.1.7 integrated assembler. Identical schedules share a symbol. */
.text

/* -mcpu=generic -O2 */
.p2align 6
.global gcc_generic
.type gcc_generic,%function
gcc_generic:
    mov x5, 0
    .p2align 3,,7
1:
    ldr q1, [x2, x5]
    ldr q0, [x1, x5]
    ldr q31, [x3, x5]
    eor v0.16b, v1.16b, v0.16b
    ldr q30, [x4, x5]
    eor v31.16b, v0.16b, v31.16b
    eor v30.16b, v31.16b, v30.16b
    str q30, [x0, x5]
    add x5, x5, 16
    cmp x5, 4096
    bne 1b
    ret
.size gcc_generic, .-gcc_generic

/* -mcpu=generic -O3 -funroll-loops */
.p2align 6
.global unrolled_generic
.type unrolled_generic,%function
unrolled_generic:
    mov x5, 0
    .p2align 3,,7
1:
    add x6, x5, 16
    add x12, x5, 32
    ldr q3, [x2, x5]
    add x11, x5, 48
    ldr q2, [x1, x5]
    add x10, x5, 64
    ldr q1, [x2, x6]
    add x9, x5, 80
    ldr q0, [x1, x6]
    add x8, x5, 96
    ldr q19, [x2, x12]
    add x7, x5, 112
    ldr q18, [x1, x12]
    ldr q17, [x2, x11]
    ldr q16, [x1, x11]
    ldr q29, [x3, x5]
    ldr q7, [x2, x10]
    ldr q6, [x1, x10]
    eor v20.16b, v3.16b, v2.16b
    ldr q31, [x3, x6]
    ldr q5, [x2, x9]
    ldr q4, [x1, x9]
    eor v22.16b, v1.16b, v0.16b
    ldr q21, [x3, x12]
    eor v24.16b, v19.16b, v18.16b
    ldr q23, [x3, x11]
    eor v26.16b, v17.16b, v16.16b
    ldr q28, [x4, x5]
    ldr q25, [x3, x10]
    eor v3.16b, v20.16b, v29.16b
    eor v2.16b, v7.16b, v6.16b
    ldr q30, [x4, x6]
    ldr q27, [x3, x9]
    eor v1.16b, v22.16b, v31.16b
    eor v0.16b, v5.16b, v4.16b
    ldr q19, [x4, x12]
    eor v18.16b, v24.16b, v21.16b
    ldr q17, [x4, x11]
    eor v16.16b, v26.16b, v23.16b
    ldr q29, [x4, x10]
    eor v7.16b, v3.16b, v28.16b
    eor v6.16b, v2.16b, v25.16b
    ldr q31, [x4, x9]
    eor v5.16b, v1.16b, v30.16b
    str q7, [x0, x5]
    add x5, x5, 128
    eor v4.16b, v0.16b, v27.16b
    eor v20.16b, v18.16b, v19.16b
    eor v22.16b, v16.16b, v17.16b
    str q5, [x0, x6]
    eor v21.16b, v6.16b, v29.16b
    eor v24.16b, v4.16b, v31.16b
    str q20, [x0, x12]
    str q22, [x0, x11]
    ldr q23, [x2, x8]
    str q21, [x0, x10]
    ldr q26, [x1, x8]
    str q24, [x0, x9]
    ldr q25, [x3, x8]
    ldr q28, [x2, x7]
    ldr q3, [x1, x7]
    eor v2.16b, v23.16b, v26.16b
    ldr q27, [x3, x7]
    eor v1.16b, v28.16b, v3.16b
    ldr q0, [x4, x8]
    eor v19.16b, v2.16b, v25.16b
    ldr q30, [x4, x7]
    eor v18.16b, v1.16b, v27.16b
    eor v17.16b, v19.16b, v0.16b
    eor v16.16b, v18.16b, v30.16b
    str q17, [x0, x8]
    str q16, [x0, x7]
    cmp x5, 4096
    bne 1b
    ret
.size unrolled_generic, .-unrolled_generic

/* -mcpu=neoverse-v2 -O2 */
.p2align 6
.global gcc_native
.type gcc_native,%function
gcc_native:
    mov x5, 0
    .p2align 5,,15
1:
    ldr q0, [x4, x5]
    ldr q30, [x3, x5]
    ldr q29, [x2, x5]
    ldr q31, [x1, x5]
    eor v30.16b, v0.16b, v30.16b
    eor v31.16b, v29.16b, v31.16b
    eor v31.16b, v30.16b, v31.16b
    str q31, [x0, x5]
    add x5, x5, 16
    cmp x5, 4096
    bne 1b
    ret
.size gcc_native, .-gcc_native

/* -mcpu=neoverse-v2 -O3 -funroll-loops */
.p2align 6
.global unrolled_native
.type unrolled_native,%function
unrolled_native:
    mov x5, 0
    .p2align 5,,15
1:
    add x6, x5, 16
    ldr q1, [x4, x5]
    add x12, x5, 32
    add x11, x5, 48
    add x10, x5, 64
    ldr q27, [x3, x5]
    add x9, x5, 80
    add x8, x5, 96
    add x7, x5, 112
    ldr q26, [x2, x5]
    ldr q28, [x1, x5]
    ldr q0, [x4, x6]
    eor v2.16b, v1.16b, v27.16b
    ldr q30, [x3, x6]
    ldr q29, [x2, x6]
    eor v3.16b, v26.16b, v28.16b
    ldr q31, [x1, x6]
    ldr q5, [x4, x12]
    eor v17.16b, v0.16b, v30.16b
    eor v4.16b, v2.16b, v3.16b
    ldr q7, [x3, x12]
    ldr q6, [x2, x12]
    eor v18.16b, v29.16b, v31.16b
    str q4, [x0, x5]
    add x5, x5, 128
    ldr q16, [x1, x12]
    ldr q20, [x4, x11]
    eor v21.16b, v5.16b, v7.16b
    eor v19.16b, v17.16b, v18.16b
    ldr q22, [x3, x11]
    ldr q25, [x1, x11]
    eor v24.16b, v6.16b, v16.16b
    str q19, [x0, x6]
    ldr q23, [x2, x11]
    ldr q1, [x4, x10]
    eor v27.16b, v20.16b, v22.16b
    eor v26.16b, v21.16b, v24.16b
    ldr q28, [x3, x10]
    ldr q0, [x2, x10]
    eor v30.16b, v23.16b, v25.16b
    str q26, [x0, x12]
    ldr q29, [x1, x10]
    ldr q2, [x4, x9]
    eor v3.16b, v1.16b, v28.16b
    eor v31.16b, v27.16b, v30.16b
    ldr q5, [x3, x9]
    ldr q17, [x2, x9]
    eor v4.16b, v0.16b, v29.16b
    str q31, [x0, x11]
    ldr q7, [x1, x9]
    eor v6.16b, v2.16b, v5.16b
    eor v18.16b, v3.16b, v4.16b
    ldr q16, [x4, x8]
    ldr q20, [x3, x8]
    eor v21.16b, v17.16b, v7.16b
    str q18, [x0, x10]
    eor v19.16b, v6.16b, v21.16b
    eor v22.16b, v16.16b, v20.16b
    str q19, [x0, x9]
    ldr q23, [x2, x8]
    ldr q24, [x1, x8]
    ldr q25, [x4, x7]
    ldr q1, [x3, x7]
    ldr q27, [x2, x7]
    eor v26.16b, v23.16b, v24.16b
    ldr q0, [x1, x7]
    eor v30.16b, v25.16b, v1.16b
    eor v28.16b, v22.16b, v26.16b
    eor v29.16b, v27.16b, v0.16b
    str q28, [x0, x8]
    eor v2.16b, v30.16b, v29.16b
    str q2, [x0, x7]
    cmp x5, 4096
    bne 1b
    ret
.size unrolled_native, .-unrolled_native
