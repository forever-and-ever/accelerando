/* 26 vector sectors; six finish on the integer side. */
.text
.p2align 6
.global accelerando_xor4096
.type accelerando_xor4096,%function
accelerando_xor4096:
    ldp q0, q1, [x1]
    ldp q2, q3, [x1, #32]
    ldp q4, q5, [x2]
    eor v0.16b, v0.16b, v4.16b
    eor v1.16b, v1.16b, v5.16b
    stp q0, q1, [x0]
    ldp q6, q7, [x2, #32]
    ldp q16, q17, [x1, #64]
    ldp q18, q19, [x1, #96]
    eor v2.16b, v2.16b, v6.16b
    eor v3.16b, v3.16b, v7.16b
    stp q2, q3, [x0, #32]
    ldp q20, q21, [x2, #64]
    ldp q22, q23, [x2, #96]
    ldp q24, q25, [x1, #128]
    eor v16.16b, v16.16b, v20.16b
    eor v17.16b, v17.16b, v21.16b
    stp q16, q17, [x0, #64]
    ldp q26, q27, [x1, #160]
    ldp q28, q29, [x2, #128]
    ldp q30, q31, [x2, #160]
    eor v18.16b, v18.16b, v22.16b
    eor v19.16b, v19.16b, v23.16b
    stp q18, q19, [x0, #96]
    ldp q0, q1, [x1, #192]
    ldp q4, q5, [x1, #224]
    ldp q2, q3, [x2, #192]
    eor v24.16b, v24.16b, v28.16b
    eor v25.16b, v25.16b, v29.16b
    stp q24, q25, [x0, #128]
    ldp q6, q7, [x2, #224]
    ldp q16, q17, [x1, #256]
    ldp q20, q21, [x1, #288]
    eor v26.16b, v26.16b, v30.16b
    eor v27.16b, v27.16b, v31.16b
    stp q26, q27, [x0, #160]
    ldp q18, q19, [x2, #256]
    ldp q22, q23, [x2, #288]
    ldp q24, q25, [x1, #320]
    eor v0.16b, v0.16b, v2.16b
    eor v1.16b, v1.16b, v3.16b
    stp q0, q1, [x0, #192]
    ldp q28, q29, [x1, #352]
    ldp q26, q27, [x2, #320]
    ldp q30, q31, [x2, #352]
    eor v4.16b, v4.16b, v6.16b
    eor v5.16b, v5.16b, v7.16b
    stp q4, q5, [x0, #224]
    ldp q0, q1, [x1, #384]
    ldp q2, q3, [x2, #384]
    eor v16.16b, v16.16b, v18.16b
    eor v17.16b, v17.16b, v19.16b
    stp q16, q17, [x0, #256]
    eor v20.16b, v20.16b, v22.16b
    eor v21.16b, v21.16b, v23.16b
    stp q20, q21, [x0, #288]
    eor v24.16b, v24.16b, v26.16b
    eor v25.16b, v25.16b, v27.16b
    stp q24, q25, [x0, #320]
    eor v28.16b, v28.16b, v30.16b
    eor v29.16b, v29.16b, v31.16b
    stp q28, q29, [x0, #352]
    eor v0.16b, v0.16b, v2.16b
    eor v1.16b, v1.16b, v3.16b
    stp q0, q1, [x0, #384]
    ldp x3, x4, [x1, #416]
    ldp x5, x6, [x2, #416]
    eor x3, x3, x5
    eor x4, x4, x6
    stp x3, x4, [x0, #416]
    ldp x7, x8, [x1, #432]
    ldp x9, x10, [x2, #432]
    eor x7, x7, x9
    eor x8, x8, x10
    stp x7, x8, [x0, #432]
    ldp x11, x12, [x1, #448]
    ldp x13, x14, [x2, #448]
    eor x11, x11, x13
    eor x12, x12, x14
    stp x11, x12, [x0, #448]
    ldp x3, x4, [x1, #464]
    ldp x5, x6, [x2, #464]
    eor x3, x3, x5
    eor x4, x4, x6
    stp x3, x4, [x0, #464]
    ldp x7, x8, [x1, #480]
    ldp x9, x10, [x2, #480]
    eor x7, x7, x9
    eor x8, x8, x10
    stp x7, x8, [x0, #480]
    ldp x11, x12, [x1, #496]
    ldp x13, x14, [x2, #496]
    eor x11, x11, x13
    eor x12, x12, x14
    stp x11, x12, [x0, #496]
    ret
.size accelerando_xor4096, .-accelerando_xor4096
.section .note.GNU-stack,"",%progbits
