// X0 source, X1 element count, X2 aligned destination.
// Each iteration writes g runs of eight 16-byte sectors.
.arch armv8.2-a+sve
.text
.macro deposit form, lo, hi, disp
.ifc \form,p
    stp \lo, \hi, [x2, #(\disp)]
.else
    str \lo, [x2, #(\disp)]
    str \hi, [x2, #(\disp+16)]
.endif
.endm

.macro strip form, g, tag, get, lane, a, count
.p2align 6
.global strip_\form\g\()_\tag
.hidden strip_\form\g\()_\tag
.type strip_\form\g\()_\tag,%function
strip_\form\g\()_\tag:
    ptrue p1.\lane, vl\count
    sub x1, x1, #(8*\g*\count)
    mov x3, #\count
    mov x4, #(2*\count)
    mov x5, #(3*\count)
    mov x6, #(4*\count)
    mov x7, #(5*\count)
    mov x8, #(6*\count)
    mov x9, #(7*\count)
1:
.set .Loff\@, 0
.rept \g
    \get {z0.\lane}, p1/z, [x0]
    \get {z1.\lane}, p1/z, [x0, x3, lsl #\a]
    deposit \form, q0, q1, .Loff\@
    \get {z2.\lane}, p1/z, [x0, x4, lsl #\a]
    \get {z3.\lane}, p1/z, [x0, x5, lsl #\a]
    deposit \form, q2, q3, .Loff\@+32
    \get {z4.\lane}, p1/z, [x0, x6, lsl #\a]
    \get {z5.\lane}, p1/z, [x0, x7, lsl #\a]
    deposit \form, q4, q5, .Loff\@+64
    \get {z6.\lane}, p1/z, [x0, x8, lsl #\a]
    \get {z7.\lane}, p1/z, [x0, x9, lsl #\a]
    deposit \form, q6, q7, .Loff\@+96
    add x0, x0, #(8*\count<<\a)
.set .Loff\@, .Loff\@+128
.endr
    add x2, x2, #(128*\g)
    subs x1, x1, #(8*\g*\count)
    b.hs 1b
    ret
.size strip_\form\g\()_\tag,.-strip_\form\g\()_\tag
.endm

.macro family form, g
strip \form, \g, u8_16,  ld1b,  h, 0, 8
strip \form, \g, i8_16,  ld1sb, h, 0, 8
strip \form, \g, u8_32,  ld1b,  s, 0, 4
strip \form, \g, i8_32,  ld1sb, s, 0, 4
strip \form, \g, u16_32, ld1h,  s, 1, 4
strip \form, \g, i16_32, ld1sh, s, 1, 4
strip \form, \g, u8_64,  ld1b,  d, 0, 2
strip \form, \g, i8_64,  ld1sb, d, 0, 2
strip \form, \g, u16_64, ld1h,  d, 1, 2
strip \form, \g, i16_64, ld1sh, d, 1, 2
strip \form, \g, u32_64, ld1w,  d, 2, 2
strip \form, \g, i32_64, ld1sw, d, 2, 2
.endm

family p, 8
.ifdef TOURNAMENT
.irp n, 1, 2, 3, 4, 5, 6, 7
family p, \n
family s, \n
.endr
family s, 8
.endif
.purgem family
.purgem strip
.purgem deposit
.section .note.GNU-stack,"",%progbits
