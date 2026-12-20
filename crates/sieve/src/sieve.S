// X0: byte pointer. X1: length. W0: all bytes below 128.
// SVE. At least 176 distinct 16-byte sectors. No padding required.
.arch armv8.2-a+sve
.text
.p2align 6
.global accelerando_sieve
.hidden accelerando_sieve
.type accelerando_sieve,%function
accelerando_sieve:
    and x3, x0, #-16
    add x3, x3, #16
    sub x2, x3, x0
    sub x1, x1, x2
    sub x1, x1, #97
    and x4, x1, #15
    add x4, x4, #1
    add x5, x3, #96
    and x6, x1, #-16
    add x6, x5, x6

    whilelo p0.b, xzr, x2
    ld1b {z0.b}, p0/z, [x0]
    whilelo p1.b, xzr, x4
    ld1b {z1.b}, p1/z, [x6]
    ldr q2, [x3, #0]
    ldr q3, [x3, #16]
    ldr q4, [x3, #32]
    ldr q5, [x3, #48]
    ldr q6, [x3, #64]
    ldr q7, [x3, #80]

    mov x2, xzr
    mov x3, xzr
    sub x1, x1, #192

// 192 bytes: four triples. Two Q loads and one X pair each.
.Lturn:
    ldr q16, [x5, #0]
    ldr q17, [x5, #16]
    ldp x6, x7, [x5, #32]
    orr x6, x6, x7
    orr x2, x2, x6
    orr v1.16b, v1.16b, v17.16b
    orr v0.16b, v0.16b, v16.16b

    ldr q18, [x5, #48]
    ldr q19, [x5, #64]
    ldp x8, x9, [x5, #80]
    orr x8, x8, x9
    orr x3, x3, x8
    orr v3.16b, v3.16b, v19.16b
    orr v2.16b, v2.16b, v18.16b

    ldr q20, [x5, #96]
    ldr q21, [x5, #112]
    ldp x10, x11, [x5, #128]
    orr x10, x10, x11
    orr x2, x2, x10
    orr v5.16b, v5.16b, v21.16b
    orr v4.16b, v4.16b, v20.16b

    ldr q22, [x5, #144]
    ldr q23, [x5, #160]
    ldp x12, x13, [x5, #176]
    orr x12, x12, x13
    orr x3, x3, x12
    orr v7.16b, v7.16b, v23.16b
    orr v6.16b, v6.16b, v22.16b

    add x5, x5, #192
    subs x1, x1, #192
    b.hs .Lturn

// Recover the low byte count after the failing subtraction.
    add x1, x1, #192
    tbz x1, #7, 2f
    ldr q16, [x5, #0]
    ldr q17, [x5, #16]
    ldr q18, [x5, #32]
    orr v2.16b, v2.16b, v18.16b
    orr v1.16b, v1.16b, v17.16b
    orr v0.16b, v0.16b, v16.16b
    ldr q19, [x5, #48]
    ldr q20, [x5, #64]
    ldr q21, [x5, #80]
    orr v5.16b, v5.16b, v21.16b
    orr v4.16b, v4.16b, v20.16b
    orr v3.16b, v3.16b, v19.16b
    ldr q22, [x5, #96]
    ldr q23, [x5, #112]
    orr v7.16b, v7.16b, v23.16b
    orr v6.16b, v6.16b, v22.16b
    add x5, x5, #128
2:
    tbz x1, #6, 2f
    ldr q16, [x5, #0]
    ldr q17, [x5, #16]
    ldr q18, [x5, #32]
    orr v2.16b, v2.16b, v18.16b
    orr v1.16b, v1.16b, v17.16b
    orr v0.16b, v0.16b, v16.16b
    ldr q19, [x5, #48]
    orr v3.16b, v3.16b, v19.16b
    add x5, x5, #64
2:
    tbz x1, #5, 2f
    ldr q16, [x5, #0]
    ldr q17, [x5, #16]
    orr v1.16b, v1.16b, v17.16b
    orr v0.16b, v0.16b, v16.16b
    add x5, x5, #32
2:
    tbz x1, #4, 2f
    ldr q16, [x5, #0]
    orr v0.16b, v0.16b, v16.16b
2:

// Z survives only if neither side found a non-ASCII byte.
    orr x2, x2, x3
    and x2, x2, #0x8080808080808080
    orr v0.16b, v0.16b, v1.16b
    orr v2.16b, v2.16b, v3.16b
    orr v4.16b, v4.16b, v5.16b
    orr v6.16b, v6.16b, v7.16b
    orr v0.16b, v0.16b, v2.16b
    orr v4.16b, v4.16b, v6.16b
    orr v0.16b, v0.16b, v4.16b
    ptrue p0.b, vl16
    cmplt p0.b, p0/z, z0.b, #0
    ccmp x2, #0, #0, eq
    cset w0, eq
    ret
.size accelerando_sieve,.-accelerando_sieve
.section .note.GNU-stack,"",%progbits
