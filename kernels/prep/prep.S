// dav1d 8 bpc mct: x0 = tmp, x1 = src, x2 = src_stride.
// w = h = 64, mx = my = 0. Each row yields four pairs of Q registers.
.text
.macro pair off, lo=q2, hi=q3
    .if (mask >> site) & 1
        str \lo, [x0, #(\off)]
        str \hi, [x0, #(\off+16)]
    .else
        stp \lo, \hi, [x0, #(\off)]
    .endif
    .set site, site+1
.endm

.macro prep name, rows, split=0, skew=0
.p2align 6
.if \skew
    .space \skew
.endif
.global \name
.type \name,%function
\name:
    mov w7, #(64/\rows)
1:
    .set offset, 0
    .set mask, \split
    .set site, 0
    .rept \rows
        .irp col, 0,32
            ldp q0, q1, [x1, #\col]
            ushll  v2.8h, v0.8b, #4
            ushll2 v3.8h, v0.16b, #4
            pair offset
            ushll  v2.8h, v1.8b, #4
            ushll2 v3.8h, v1.16b, #4
            pair offset+32
            .set offset, offset+64
        .endr
        add x1, x1, x2
    .endr
    add x0, x0, #(\rows*128)
    subs w7, w7, #1
    b.ne 1b
    ret
.size \name,.-\name
.endm
prep accelerando_prep64, 2
#ifdef PREP_CONTROLS
prep group1, 1
prep group4, 4
prep group8, 8
prep first, 2, 0x01
prep odd,   2, 0x55
prep even,  2, 0xaa
prep split, 2, 0xff
#endif
.section .note.GNU-stack,"",%progbits
