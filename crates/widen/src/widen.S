// X0 source, X1 element count, X2 destination. Natural alignment.
// The destination spans at least 26 aligned 16-byte sectors.
.arch armv8.2-a+sve
.text

.macro widen tag, get, put, lane, a, b, count
.p2align 6
.global accelerando_\tag
.hidden accelerando_\tag
.type accelerando_\tag,%function
accelerando_\tag:
    ubfx x3, x2, #\b, #(4-\b)
    mov x4, #\count
    sub x3, x4, x3
    whilelo p0.\lane, xzr, x3
    ptrue p1.\lane, vl\count
    \get {z0.\lane}, p0/z, [x0]
    \put {z0.\lane}, p0, [x2]
    add x0, x0, x3, lsl #\a
    add x2, x2, x3, lsl #\b

    sub x1, x1, x3
    sub x1, x1, #(8*\count+1)
    mov x3, #\count
    mov x4, #(2*\count)
    mov x5, #(3*\count)
    mov x6, #(4*\count)
    mov x7, #(5*\count)
    mov x8, #(6*\count)
    mov x9, #(7*\count)

    and x10, x1, #(\count-1)
    add x10, x10, #1
    whilelo p0.\lane, xzr, x10
1:
    \get {z0.\lane}, p1/z, [x0]
    \get {z1.\lane}, p1/z, [x0, x3, lsl #\a]
    stp q0, q1, [x2]
    \get {z2.\lane}, p1/z, [x0, x4, lsl #\a]
    \get {z3.\lane}, p1/z, [x0, x5, lsl #\a]
    stp q2, q3, [x2, #32]
    \get {z4.\lane}, p1/z, [x0, x6, lsl #\a]
    \get {z5.\lane}, p1/z, [x0, x7, lsl #\a]
    stp q4, q5, [x2, #64]
    \get {z6.\lane}, p1/z, [x0, x8, lsl #\a]
    \get {z7.\lane}, p1/z, [x0, x9, lsl #\a]
    stp q6, q7, [x2, #96]
    add x0, x0, #(8*\count<<\a)
    add x2, x2, #128
    subs x1, x1, #(8*\count)
    b.hs 1b

// The failing subtraction preserves the three remainder bits.
    tbz x1, #(6-\b), 2f
    \get {z0.\lane}, p1/z, [x0]
    \get {z1.\lane}, p1/z, [x0, x3, lsl #\a]
    stp q0, q1, [x2]
    \get {z2.\lane}, p1/z, [x0, x4, lsl #\a]
    \get {z3.\lane}, p1/z, [x0, x5, lsl #\a]
    stp q2, q3, [x2, #32]
    add x0, x0, #(4*\count<<\a)
    add x2, x2, #64
2:
    tbz x1, #(5-\b), 3f
    \get {z0.\lane}, p1/z, [x0]
    \get {z1.\lane}, p1/z, [x0, x3, lsl #\a]
    stp q0, q1, [x2]
    add x0, x0, #(2*\count<<\a)
    add x2, x2, #32
3:
    tbz x1, #(4-\b), 4f
    \get {z0.\lane}, p1/z, [x0]
    str q0, [x2]
    add x0, x0, #(\count<<\a)
    add x2, x2, #16
4:
    \get {z0.\lane}, p0/z, [x0]
    \put {z0.\lane}, p0, [x2]
    ret
.size accelerando_\tag,.-accelerando_\tag
.endm

widen u8_16,  ld1b,  st1h, h, 0, 1, 8
widen i8_16,  ld1sb, st1h, h, 0, 1, 8
widen u8_32,  ld1b,  st1w, s, 0, 2, 4
widen i8_32,  ld1sb, st1w, s, 0, 2, 4
widen u16_32, ld1h,  st1w, s, 1, 2, 4
widen i16_32, ld1sh, st1w, s, 1, 2, 4
widen u8_64,  ld1b,  st1d, d, 0, 3, 2
widen i8_64,  ld1sb, st1d, d, 0, 3, 2
widen u16_64, ld1h,  st1d, d, 1, 3, 2
widen i16_64, ld1sh, st1d, d, 1, 3, 2
widen u32_64, ld1w,  st1d, d, 2, 3, 2
widen i32_64, ld1sw, st1d, d, 2, 3, 2
.purgem widen
.section .note.GNU-stack,"",%progbits
