/* AAPCS64: x0, x2 point to row zero; x1, x3 are signed byte strides. */
.text
.p2align 4
.global accelerando_sad16
.type accelerando_sad16,%function
accelerando_sad16:
    .macro row reduce
    ld1    {v0.16b}, [x0], x1
    ld1    {v1.16b}, [x2], x3
    uabd   v0.16b, v0.16b, v1.16b
    \reduce v2.8h, v0.16b
    .endm
    row    uaddlp
    .rept  15
    row    uadalp
    .endr
    uaddlv s0, v2.8h
    fmov   w0, s0
    ret
.size accelerando_sad16, .-accelerando_sad16
.section .note.GNU-stack,"",%progbits
