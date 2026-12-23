// Isolate the producer, spacing and consumers of one vector store.
// Forms 1–4 write the first 32 input bytes repeatedly, not a prediction.
.macro site_cut form, reg
    .if \form == 5
        ushll v6.8h, v\reg\().8b, #4
    .elseif \form == 6
        add x6, x1, x2
    .endif
    .if \form == 2
        add x6, x1, x2
        add x5, x1, x2
    .elseif \form == 4
        ushll  v2.8h, v4.8b, #4
        ushll2 v3.8h, v4.16b, #4
    .elseif \form != 3
        ushll  v2.8h, v\reg\().8b, #4
        ushll2 v3.8h, v\reg\().16b, #4
    .endif
    .if \form >= 1 && \form <= 4
        pair (32*site), q4, q5
    .else
        pair (32*site)
    .endif
    .if \form == 7
        ushll v6.8h, v\reg\().8b, #4
    .endif
.endm

.macro cut name, form, split
.p2align 6
.global \name
.type \name,%function
\name:
    ldp q4, q5, [x1]
    mov w7, #32
1:
    .set mask, \split
    .set site, 0
    .rept 2
        .irp col, 0,32
            .if \form != 3 && \form != 4
                ldp q0, q1, [x1, #\col]
            .endif
            site_cut \form, 0
            site_cut \form, 1
        .endr
        add x1, x1, x2
    .endr
    add x0, x0, #256
    subs w7, w7, #1
    b.ne 1b
    ret
.size \name,.-\name
.endm
