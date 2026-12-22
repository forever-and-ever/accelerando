// X0 source, X1 elements, X2 destination. Full-vector rows only.
.arch armv8.2-a+sve
.text

.macro wave op, lane, pg, base
    \op {z0.\lane}, \pg, [\base, #0, mul vl]
    \op {z1.\lane}, \pg, [\base, #1, mul vl]
    \op {z2.\lane}, \pg, [\base, #2, mul vl]
    \op {z3.\lane}, \pg, [\base, #3, mul vl]
    \op {z4.\lane}, \pg, [\base, #4, mul vl]
    \op {z5.\lane}, \pg, [\base, #5, mul vl]
    \op {z6.\lane}, \pg, [\base, #6, mul vl]
    \op {z7.\lane}, \pg, [\base, #7, mul vl]
.endm

.macro falx shift, tag, get, put, lane, inc
.p2align 6
.global falx_\shift\()_\tag
.hidden falx_\shift\()_\tag
.type falx_\shift\()_\tag,%function
falx_\shift\()_\tag:
    ptrue p0.\lane
.ifc \lane,s
    cntw x3, all, mul #8
.else
    cnt\lane x3, all, mul #8
.endif
.if \shift
    lsl x3, x3, #\shift
.endif
1:
.rept (1<<\shift)
    wave \get, \lane, p0/z, x0
    wave \put, \lane, p0, x2
    addvl x0, x0, #\inc
    addvl x2, x2, #8
.endr
    subs x1, x1, x3
    b.ne 1b
    ret
.size falx_\shift\()_\tag,.-falx_\shift\()_\tag
.endm

.macro fleet s
falx \s, u8_16,  ld1b,  st1h, h, 4
falx \s, i8_16,  ld1sb, st1h, h, 4
falx \s, u8_32,  ld1b,  st1w, s, 2
falx \s, i8_32,  ld1sb, st1w, s, 2
falx \s, u16_32, ld1h,  st1w, s, 4
falx \s, i16_32, ld1sh, st1w, s, 4
falx \s, u8_64,  ld1b,  st1d, d, 1
falx \s, i8_64,  ld1sb, st1d, d, 1
falx \s, u16_64, ld1h,  st1d, d, 2
falx \s, i16_64, ld1sh, st1d, d, 2
falx \s, u32_64, ld1w,  st1d, d, 4
falx \s, i32_64, ld1sw, st1d, d, 4
.endm

fleet 3
.ifdef CONTEST
fleet 0
fleet 1
fleet 2
.endif
.purgem wave
.purgem fleet
.purgem falx
.section .note.GNU-stack,"",%progbits
