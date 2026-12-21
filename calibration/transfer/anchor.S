// g rows per trip. A missing read reuses the payload from row zero.
// Match the low-vector loop's addressing and register schedule.
.arch armv8.2-a+sve
.text

.macro group i, a, b, x, y, l, p, s, form, base, src
.if \form == 2
.if \l
    ldr q\src, [x0, #(16*\i)]
.endif
    trn1 v\a\().16b, v\src\().16b, v16.16b
    trn2 v\b\().16b, v\src\().16b, v16.16b
.elseif \i < \l
.if \form == 0
.if \i == 0
    ld1d {z\a\().d}, p0/z, [x0]
.else
    ld1d {z\a\().d}, p0/z, [x0, x\x, lsl #3]
.endif
    ld1d {z\b\().d}, p0/z, [x0, x\y, lsl #3]
.else
    ldr q\a, [x0, #(32*\i)]
    ldr q\b, [x0, #(32*\i+16)]
.endif
.endif
.if \i < \p
    stp q\a, q\b, [x2, #(\base+32*\i)]
.elseif \i < \p+\s
    str q\a, [x2, #(\base+32*\i)]
    str q\b, [x2, #(\base+32*\i+16)]
.endif
.endm

.macro stream op, pg, base
    \op {z0.d}, \pg, [\base, #0, mul vl]
    \op {z1.d}, \pg, [\base, #1, mul vl]
    \op {z2.d}, \pg, [\base, #2, mul vl]
    \op {z3.d}, \pg, [\base, #3, mul vl]
    \op {z4.d}, \pg, [\base, #4, mul vl]
    \op {z5.d}, \pg, [\base, #5, mul vl]
    \op {z6.d}, \pg, [\base, #6, mul vl]
    \op {z7.d}, \pg, [\base, #7, mul vl]
.endm

.macro mixture tag, l, p, s, g, form
.p2align 6
.global \tag
.type \tag,%function
\tag:
.if \form == 3
    ptrue p0.d
    stream ld1d, p0/z, x0
1:
.rept \g
.if \l
    stream ld1d, p0/z, x0
.endif
.if \s
    stream st1d, p0, x2
.endif
    addvl x0, x0, #8
    addvl x2, x2, #8
.endr
.else
    ptrue p0.d, vl2
    mov x3, #2
    mov x4, #4
    mov x5, #6
    mov x6, #8
    mov x7, #10
    mov x8, #12
    mov x9, #14
.if \form == 2
    movi v16.16b, #173
    ldp q17, q18, [x0]
    ldp q19, q20, [x0, #32]
.else
    ldp q0, q1, [x0]
    ldp q2, q3, [x0, #32]
    ldp q4, q5, [x0, #64]
    ldp q6, q7, [x0, #96]
.endif
1:
.set .Loff\@, 0
.rept \g
    group 0, 0, 1, 0, 3, \l, \p, \s, \form, .Loff\@, 17
    group 1, 2, 3, 4, 5, \l, \p, \s, \form, .Loff\@, 18
    group 2, 4, 5, 6, 7, \l, \p, \s, \form, .Loff\@, 19
    group 3, 6, 7, 8, 9, \l, \p, \s, \form, .Loff\@, 20
    add x0, x0, #128
.set .Loff\@, .Loff\@+128
.endr
    add x2, x2, #(128*\g)
.endif
    subs x1, x1, #1
    b.ne 1b
    ret
.size \tag,.-\tag
.endm

#define ARM(tag, l, p, s, g, form) mixture tag, l, p, s, g, form
#include "tuples.h"
.section .note.GNU-stack,"",%progbits
