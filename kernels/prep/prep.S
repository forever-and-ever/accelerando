// dav1d 8 bpc mct: x0 = tmp, x1 = src, x2 = src_stride.
// w = h = 64, mx = my = 0. Each row yields four pairs of Q registers.
.text
.macro prep name, rows
.p2align 6
.global \name
.type \name,%function
\name:
    mov w7, #(64/\rows)
1:
    .set offset, 0
    .rept \rows
        .irp col, 0,32
            ldp q0, q1, [x1, #\col]
            ushll  v2.8h, v0.8b, #4
            ushll2 v3.8h, v0.16b, #4
            stp q2, q3, [x0, #offset]
            ushll  v2.8h, v1.8b, #4
            ushll2 v3.8h, v1.16b, #4
            stp q2, q3, [x0, #offset+32]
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
#endif
.section .note.GNU-stack,"",%progbits
