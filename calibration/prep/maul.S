// Second attack on the 8-bit 64x64 integer motion predictor: i16 out = 16 * u8.
// (x0 packed output, x1 source, x2 stride, w3 = w4 = 64, w5 = w6 = 0)
// Base AAPCS64 leaves without stack use. Reads stay inside each 64-byte row.
.arch armv9-a+sve2
.text

.macro entry name
.p2align 6
.global \name
.type \name,%function
\name:
.endm

.macro leave name
    ret
.size \name,.-\name
.endm

.macro pour src, off
    ushll v16.8h,v\src\().8b,#4
    ushll2 v17.8h,v\src\().16b,#4
    stp q16,q17,[x0,#(\off)]
.endm

// One instruction loads a row and advances the source.
.macro gulp off
    ld1 {v0.16b-v3.16b},[x1],x2
    pour 0,\off
    pour 1,\off+32
    pour 2,\off+64
    pour 3,\off+96
.endm

.macro widen4 a, b
    ushll v16.8h,v\a\().8b,#4
    ushll2 v17.8h,v\a\().16b,#4
    ushll v18.8h,v\b\().8b,#4
    ushll2 v19.8h,v\b\().16b,#4
    st1 {v16.16b-v19.16b},[x0],#64
.endm

entry prep_enemy_gulp
.rept 8
.irp off,0,128,256,384,512,640,768,896
    gulp \off
.endr
    add x0,x0,#1024
.endr
leave prep_enemy_gulp

// One instruction stores half a row and advances the output.
entry prep_enemy_spit
.rept 64
    ldp q0,q1,[x1]
    widen4 0,1
    ldp q2,q3,[x1,#32]
    add x1,x1,x2
    widen4 2,3
.endr
leave prep_enemy_spit

entry prep_enemy_feast
.rept 64
    ld1 {v0.16b-v3.16b},[x1],x2
    widen4 0,1
    widen4 2,3
.endr
leave prep_enemy_feast

// Carry-less multiplication by 16 in place of the widening shift.
.macro clmul src, off
    pmull v16.8h,v\src\().8b,v7.8b
    pmull2 v17.8h,v\src\().16b,v7.16b
    stp q16,q17,[x0,#(\off)]
.endm
entry prep_enemy_clmul
    movi v7.16b,#16
.rept 8
.irp off,0,128,256,384,512,640,768,896
    ldp q0,q1,[x1]
    clmul 0,\off
    clmul 1,\off+32
    ldp q2,q3,[x1,#32]
    add x1,x1,x2
    clmul 2,\off+64
    clmul 3,\off+96
.endr
    add x0,x0,#1024
.endr
leave prep_enemy_clmul

// Shift low and high output bytes separately and interleave them in the store.
// VL128 only.
.macro zipper src, at
    shl v16.16b,v\src\().16b,#4
    ushr v17.16b,v\src\().16b,#4
    st2b {z16.b,z17.b},p0,[x0,#(\at),mul vl]
.endm
entry prep_enemy_zipper
    ptrue p0.b
    add x0,x0,#256
.rept 16
.irp at,-16,-8,0,8
    ldp q0,q1,[x1]
    zipper 0,\at
    zipper 1,\at+2
    ldp q2,q3,[x1,#32]
    add x1,x1,x2
    zipper 2,\at+4
    zipper 3,\at+6
.endr
    add x0,x0,#512
.endr
leave prep_enemy_zipper

// Probes, not predictors. Each repeats a group 256 times, 16 per iteration.
// Those that store fill 8 KiB from the first 16 source bytes; ferry widens
// nothing and stores each 16-byte source block twice, at stride 64 only.
.macro probe name, body
entry \name
    ldr q0,[x1]
    mov w7,#16
1:
.set .Loff,0
.rept 16
    \body
.set .Loff,.Loff+32
.endr
    add x0,x0,#512
    subs w7,w7,#1
    b.ne 1b
leave \name
.endm

.macro shift2
    ushll v16.8h,v0.8b,#4
    ushll2 v17.8h,v0.16b,#4
.endm
.macro fill2
    stp q0,q0,[x0,#.Loff]
.endm

// 1024 shifts.
.macro anvil
    shift2
    shift2
.endm
// 1024 shifts, 1024 additions.
.macro ballast
    ushll v16.8h,v0.8b,#4
    add x8,x2,#1
    ushll2 v17.8h,v0.16b,#4
    add x9,x2,#2
    ushll v18.8h,v0.8b,#4
    add x10,x2,#3
    ushll2 v19.8h,v0.16b,#4
    add x11,x2,#4
.endm
// 256 store pairs, 1536 additions.
.macro freight
    add x8,x2,#1
    add x9,x2,#2
    add x10,x2,#3
    fill2
    add x11,x2,#4
    add x12,x2,#5
    add x13,x2,#6
.endm
// 256 store pairs, 512 shifts, neither feeding the other.
.macro husk
    shift2
    fill2
.endm
// husk with 256 loads into integer registers.
.macro huskx
    ldr x8,[x1]
    shift2
    fill2
.endm
// husk with 128 pairs of loads into vector registers.
.macro huskq
.if .Loff & 32
    shift2
.else
    ldp q2,q3,[x1]
    shift2
.endif
    fill2
.endm
// The predictor's loads and stores without its shifts.
.macro ferry
.if .Loff & 32
    stp q3,q3,[x0,#.Loff]
.else
    ldp q2,q3,[x1],#32
    stp q2,q2,[x0,#.Loff]
.endif
.endm

probe prep_probe_anvil, anvil
probe prep_probe_ballast, ballast
probe prep_probe_freight, freight
probe prep_probe_husk, husk
probe prep_probe_huskx, huskx
probe prep_probe_huskq, huskq
probe prep_probe_ferry, ferry

.section .note.GNU-stack,"",%progbits
