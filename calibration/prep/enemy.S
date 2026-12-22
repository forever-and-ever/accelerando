// Rivals for the 8-bit 64x64 integer motion predictor: i16 out = 16 * u8 in.
// (x0 packed output, x1 source, x2 stride, w3 = w4 = 64, w5 = w6 = 0)
// Base AAPCS64 leaves without stack use. Reads stay inside each 64-byte row
// and, in turn and audit, the output. Any stride unless named 64.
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

.macro masks
    mov x16,#0x0000ffff0000ffff
    mov x17,#0x0ff00ff00ff00ff0
.endm

.macro pour src, off
    ushll v16.8h,v\src\().8b,#4
    ushll2 v17.8h,v\src\().16b,#4
    stp q16,q17,[x0,#(\off)]
.endm

// Row macros write 128 bytes at x0 + off and advance x1. Pair macros write 256.

// 16 V uops.
.macro plain off
    ldp q0,q1,[x1]
    pour 0,\off
    pour 1,\off+32
    ldp q2,q3,[x1,#32]
    add x1,x1,x2
    pour 2,\off+64
    pour 3,\off+96
.endm

// 14 V uops. The last 8 pixels use integer pipes: four zero-extended bytes
// become four halfwords scaled by 16. At most three non-V ops separate V ops.
.macro laced off
    ldp q0,q1,[x1]
    ldp w8,w9,[x1,#56]
    ushll v16.8h,v0.8b,#4
    ushll2 v17.8h,v0.16b,#4
    orr x8,x8,x8,lsl #16
    stp q16,q17,[x0,#(\off)]
    orr x9,x9,x9,lsl #16
    ldr q2,[x1,#32]
    ushll v16.8h,v1.8b,#4
    and x8,x8,x16
    ushll2 v17.8h,v1.16b,#4
    and x9,x9,x16
    stp q16,q17,[x0,#(\off+32)]
    ldr d3,[x1,#48]
    orr x8,x8,x8,lsl #8
    ushll v16.8h,v2.8b,#4
    orr x9,x9,x9,lsl #8
    ushll2 v17.8h,v2.16b,#4
    add x1,x1,x2
    stp q16,q17,[x0,#(\off+64)]
    and x8,x17,x8,lsl #4
    ushll v18.8h,v3.8b,#4
    and x9,x17,x9,lsl #4
    str q18,[x0,#(\off+96)]
    stp x8,x9,[x0,#(\off+112)]
.endm

// The instructions of laced with the integer work contiguous.
.macro clotted off
    ldp q0,q1,[x1]
    ldr q2,[x1,#32]
    ldr d3,[x1,#48]
    ldp w8,w9,[x1,#56]
    add x1,x1,x2
    orr x8,x8,x8,lsl #16
    orr x9,x9,x9,lsl #16
    and x8,x8,x16
    and x9,x9,x16
    orr x8,x8,x8,lsl #8
    orr x9,x9,x9,lsl #8
    and x8,x17,x8,lsl #4
    and x9,x17,x9,lsl #4
    stp x8,x9,[x0,#(\off+112)]
    pour 0,\off
    pour 1,\off+32
    pour 2,\off+64
    ushll v18.8h,v3.8b,#4
    str q18,[x0,#(\off+96)]
.endm

// laced from the last sector to the first; x1 moves back.
.macro ebb off
    ldp w8,w9,[x1,#56]
    ldr d3,[x1,#48]
    ldr q2,[x1,#32]
    ushll v18.8h,v3.8b,#4
    orr x8,x8,x8,lsl #16
    orr x9,x9,x9,lsl #16
    str q18,[x0,#(\off+96)]
    and x8,x8,x16
    ushll v16.8h,v2.8b,#4
    and x9,x9,x16
    ushll2 v17.8h,v2.16b,#4
    orr x8,x8,x8,lsl #8
    stp q16,q17,[x0,#(\off+64)]
    ldp q0,q1,[x1]
    orr x9,x9,x9,lsl #8
    ushll v16.8h,v1.8b,#4
    and x8,x17,x8,lsl #4
    ushll2 v17.8h,v1.16b,#4
    and x9,x17,x9,lsl #4
    stp q16,q17,[x0,#(\off+32)]
    stp x8,x9,[x0,#(\off+112)]
    ushll v16.8h,v0.8b,#4
    sub x1,x1,x2
    ushll2 v17.8h,v0.16b,#4
    stp q16,q17,[x0,#(\off)]
.endm

// 12 V uops. The last 16 pixels use integer pipes.
.macro quartered off
    ldp q0,q1,[x1]
    ldp w8,w9,[x1,#48]
    ldp w10,w11,[x1,#56]
    ushll v16.8h,v0.8b,#4
    orr x8,x8,x8,lsl #16
    ushll2 v17.8h,v0.16b,#4
    orr x9,x9,x9,lsl #16
    stp q16,q17,[x0,#(\off)]
    orr x10,x10,x10,lsl #16
    orr x11,x11,x11,lsl #16
    and x8,x8,x16
    ldr q2,[x1,#32]
    and x9,x9,x16
    ushll v16.8h,v1.8b,#4
    and x10,x10,x16
    ushll2 v17.8h,v1.16b,#4
    and x11,x11,x16
    stp q16,q17,[x0,#(\off+32)]
    orr x8,x8,x8,lsl #8
    orr x9,x9,x9,lsl #8
    and x8,x17,x8,lsl #4
    and x9,x17,x9,lsl #4
    stp x8,x9,[x0,#(\off+96)]
    ushll v16.8h,v2.8b,#4
    orr x10,x10,x10,lsl #8
    ushll2 v17.8h,v2.16b,#4
    orr x11,x11,x11,lsl #8
    stp q16,q17,[x0,#(\off+64)]
    and x10,x17,x10,lsl #4
    and x11,x17,x11,lsl #4
    stp x10,x11,[x0,#(\off+112)]
    add x1,x1,x2
.endm

// 30 V uops over two rows. One sector of the second row uses integer pipes.
.macro braid off
    ldp q0,q1,[x1]
    add x10,x1,x2
    pour 0,\off
    ldp w8,w9,[x10,#56]
    pour 1,\off+32
    ldp q2,q3,[x1,#32]
    orr x8,x8,x8,lsl #16
    pour 2,\off+64
    orr x9,x9,x9,lsl #16
    and x8,x8,x16
    pour 3,\off+96
    ldp q0,q1,[x10]
    and x9,x9,x16
    pour 0,\off+128
    orr x8,x8,x8,lsl #8
    ldr q2,[x10,#32]
    pour 1,\off+160
    orr x9,x9,x9,lsl #8
    ldr d3,[x10,#48]
    pour 2,\off+192
    and x8,x17,x8,lsl #4
    add x1,x10,x2
    ushll v18.8h,v3.8b,#4
    and x9,x17,x9,lsl #4
    str q18,[x0,#(\off+224)]
    stp x8,x9,[x0,#(\off+240)]
.endm

.macro plains off
    plain \off
    plain \off+128
.endm
.macro laces off
    laced \off
    laced \off+128
.endm
.macro clots off
    clotted \off
    clotted \off+128
.endm
.macro quarters off
    quartered \off
    quartered \off+128
.endm
.macro uneven off
    laced \off
    quartered \off+128
.endm

// STP X reaches 504 bytes, so x0 moves every four rows.
.macro four pair
    \pair 0
    \pair 256
    add x0,x0,#512
.endm

.macro loop name, pair, init
entry \name
    \init
    mov w7,#8
1:
    four \pair
    four \pair
    subs w7,w7,#1
    b.ne 1b
leave \name
.endm

.macro sheet name, pair, init
entry \name
    \init
.rept 16
    four \pair
.endr
leave \name
.endm

// n of 16 sectors use integer pipes, laced between V ops.
loop prep_enemy_lace1, braid, masks
loop prep_enemy_lace2, laces, masks
loop prep_enemy_lace3, uneven, masks
loop prep_enemy_lace4, quarters, masks

// lace2's instructions, integer work contiguous.
loop prep_enemy_clot2, clots, masks

// No loop.
sheet prep_enemy_sheet0, plains
sheet prep_enemy_sheet1, braid, masks
sheet prep_enemy_sheet2, laces, masks
sheet prep_enemy_sheet3, uneven, masks

// Stride 64. No loop or per-row pointer update.
entry prep_enemy_slab64
    add x0,x0,#1024
    add x1,x1,#1024
.set .Lpage,0
.rept 4
.if .Lpage
    add x0,x0,#2048
.endif
.if .Lpage == 2
    add x1,x1,#2048
.endif
.set .Lat,1024*(.Lpage & 1)-1024
.set .Loff,-1024
.rept 32
    ldp q0,q1,[x1,#.Lat]
    pour 0,.Loff
    pour 1,.Loff+32
.set .Lat,.Lat+32
.set .Loff,.Loff+64
.endr
.set .Lpage,.Lpage+1
.endr
leave prep_enemy_slab64

// All V, no loop. Each store trails its shifts by two pairs.
.macro trail off, first
    ldp q0,q1,[x1]
    ushll v16.8h,v0.8b,#4
    ushll2 v17.8h,v0.16b,#4
.if !\first
    stp q20,q21,[x0,#(((\off+384) & 511)+64)]
.endif
    ushll v18.8h,v1.8b,#4
    ushll2 v19.8h,v1.16b,#4
.if !\first
    stp q22,q23,[x0,#(((\off+384) & 511)+96)]
.if \off == 0
    add x0,x0,#512
.endif
.endif
    ldp q2,q3,[x1,#32]
    add x1,x1,x2
    ushll v20.8h,v2.8b,#4
    ushll2 v21.8h,v2.16b,#4
    stp q16,q17,[x0,#(\off)]
    ushll v22.8h,v3.8b,#4
    ushll2 v23.8h,v3.16b,#4
    stp q18,q19,[x0,#(\off+32)]
.endm
entry prep_enemy_trail
.set .Lfirst,1
.rept 16
.irp off,0,128,256,384
    trail \off,.Lfirst
.set .Lfirst,0
.endr
.endr
    stp q20,q21,[x0,#448]
    stp q22,q23,[x0,#480]
leave prep_enemy_trail

// Walk toward the end the previous call wrote last, so uncommitted stores to
// the same lines can coalesce. The old output picks the direction: with two
// alternating sources whose first pixels differ, successive calls alternate.
entry prep_enemy_turn
    masks
    ldrh w9,[x0]
    ldrb w8,[x1]
    mov w7,#16
    cmp w9,w8,lsl #4
    b.hi 2f
1:
    four laces
    subs w7,w7,#1
    b.ne 1b
    ret
2:
    lsl x10,x2,#6
    sub x10,x10,x2
    add x1,x1,x10
    mov x9,#7680
    add x0,x0,x9
3:
    ebb 384
    ebb 256
    ebb 128
    ebb 0
    sub x0,x0,#512
    subs w7,w7,#1
    b.ne 3b
leave prep_enemy_turn

// Store 7 sectors in 8 and compare the eighth with the old output. Repairs all
// 64 compared sectors if any differs, so it gains only when outputs repeat.
.macro audit off
    ldp q0,q1,[x1]
    ldp w8,w9,[x1,#56]
    ushll v16.8h,v0.8b,#4
    ushll2 v17.8h,v0.16b,#4
    orr x8,x8,x8,lsl #16
    stp q16,q17,[x0,#(\off)]
    orr x9,x9,x9,lsl #16
    ldr q2,[x1,#32]
    and x8,x8,x16
    ushll v16.8h,v1.8b,#4
    and x9,x9,x16
    ushll2 v17.8h,v1.16b,#4
    ldp x10,x11,[x0,#(\off+112)]
    stp q16,q17,[x0,#(\off+32)]
    ldr d3,[x1,#48]
    orr x8,x8,x8,lsl #8
    orr x9,x9,x9,lsl #8
    ushll v16.8h,v2.8b,#4
    and x8,x17,x8,lsl #4
    ushll2 v17.8h,v2.16b,#4
    and x9,x17,x9,lsl #4
    stp q16,q17,[x0,#(\off+64)]
    add x1,x1,x2
    eor x8,x8,x10
    eor x9,x9,x11
    ushll v18.8h,v3.8b,#4
    orr x15,x15,x8
    orr x14,x14,x9
    str q18,[x0,#(\off+96)]
.endm
.macro audits off
    audit \off
    audit \off+128
.endm
entry prep_enemy_audit
    masks
    mov x12,x0
    mov x13,x1
    mov x14,#0
    mov x15,#0
    mov w7,#8
1:
    four audits
    four audits
    subs w7,w7,#1
    b.ne 1b
    orr x15,x15,x14
    cbnz x15,2f
    ret
2:
    add x13,x13,#56
    add x12,x12,#112
    mov w7,#64
3:
    ldr d0,[x13]
    add x13,x13,x2
    ushll v0.8h,v0.8b,#4
    str q0,[x12],#128
    subs w7,w7,#1
    b.ne 3b
leave prep_enemy_audit

// Zero source rows by cache line. Requires DCZID_EL0 to report 64 bytes.
entry prep_enemy_void
    masks
    mov w7,#64
1:
    ldp x8,x9,[x1]
    cbz x8,3f
2:
    laced 0
    add x0,x0,#128
    subs w7,w7,#1
    b.ne 1b
    ret
3:
    ldp x10,x11,[x1,#16]
    ldp x12,x13,[x1,#32]
    ldp x14,x15,[x1,#48]
    orr x9,x9,x10
    orr x11,x11,x12
    orr x13,x13,x14
    orr x9,x9,x15
    orr x11,x11,x13
    orr x9,x9,x11
    cbnz x9,2b
    dc zva,x0
    add x10,x0,#64
    dc zva,x10
    add x1,x1,x2
    add x0,x0,#128
    subs w7,w7,#1
    b.ne 1b
leave prep_enemy_void

// Physical probes, not predictors. Both fill 8 KiB from the first 16 source
// bytes, so alternating sources still change the output.

// 256 pairs: 48 bytes issued, 32 distinct. 256 cycles if a store can be
// absorbed before commit, 384 if every sector issued is committed.
entry prep_probe_weld
    ldp x8,x9,[x1]
    ldr q0,[x1]
    mov w7,#16
1:
.set .Loff,0
.rept 16
    stp q0,q0,[x0,#.Loff]
    stp x8,x9,[x0,#.Loff]
.set .Loff,.Loff+32
.endr
    add x0,x0,#512
    subs w7,w7,#1
    b.ne 1b
leave prep_probe_weld

// 256 groups of STP Q and three loads. 256 cycles if the pair takes one of four
// address slots, 320 if it takes two.
entry prep_probe_berth
    ldr q0,[x1]
    mov w7,#16
1:
.set .Loff,0
.rept 16
    stp q0,q0,[x0,#.Loff]
    ldr x8,[x1]
    ldr x9,[x1,#8]
    ldr x10,[x1,#16]
.set .Loff,.Loff+32
.endr
    add x0,x0,#512
    subs w7,w7,#1
    b.ne 1b
leave prep_probe_berth

.section .note.GNU-stack,"",%progbits
