/* Select a panel order from the two relative line phases. */
.text

.macro mix logic, r, s, t, u
    \logic v\r\().16b, v\r\().16b, v\t\().16b
    \logic v\s\().16b, v\s\().16b, v\u\().16b
.endm

/* Read A two pairs ahead of B. Store eight pairs behind B. */
.macro pipeline logic, a, b, c, d
    ldp q0, q1, [x1, #(128*0 + 32*\a)]
    ldp q2, q3, [x1, #(128*1 + 32*\a)]
    ldp q4, q5, [x1, #(128*2 + 32*\a)]
    ldp q6, q7, [x2, #(128*0 + 32*\a)]
    mix \logic, 0,1, 6,7
    ldp q6, q7, [x1, #(128*3 + 32*\a)]
    ldp q16, q17, [x2, #(128*1 + 32*\a)]
    mix \logic, 2,3, 16,17
    ldp q16, q17, [x1, #(128*0 + 32*\b)]
    ldp q18, q19, [x2, #(128*2 + 32*\a)]
    mix \logic, 4,5, 18,19
    ldp q18, q19, [x1, #(128*1 + 32*\b)]
    ldp q20, q21, [x2, #(128*3 + 32*\a)]
    mix \logic, 6,7, 20,21
    ldp q20, q21, [x1, #(128*2 + 32*\b)]
    ldp q22, q23, [x2, #(128*0 + 32*\b)]
    mix \logic, 16,17, 22,23
    ldp q22, q23, [x1, #(128*3 + 32*\b)]
    ldp q24, q25, [x2, #(128*1 + 32*\b)]
    mix \logic, 18,19, 24,25
    ldp q24, q25, [x1, #(128*0 + 32*\c)]
    ldp q26, q27, [x2, #(128*2 + 32*\b)]
    mix \logic, 20,21, 26,27
    ldp q26, q27, [x1, #(128*1 + 32*\c)]
    ldp q28, q29, [x2, #(128*3 + 32*\b)]
    mix \logic, 22,23, 28,29
    ldp q28, q29, [x1, #(128*2 + 32*\c)]
    ldp q30, q31, [x2, #(128*0 + 32*\c)]
    mix \logic, 24,25, 30,31
    stp q0, q1, [x0, #(128*0 + 32*\a)]
    ldp q0, q1, [x1, #(128*3 + 32*\c)]
    ldp q30, q31, [x2, #(128*1 + 32*\c)]
    mix \logic, 26,27, 30,31
    stp q2, q3, [x0, #(128*1 + 32*\a)]
    ldp q2, q3, [x1, #(128*0 + 32*\d)]
    ldp q30, q31, [x2, #(128*2 + 32*\c)]
    mix \logic, 28,29, 30,31
    stp q4, q5, [x0, #(128*2 + 32*\a)]
    ldp q4, q5, [x1, #(128*1 + 32*\d)]
    ldp q30, q31, [x2, #(128*3 + 32*\c)]
    mix \logic, 0,1, 30,31
    stp q6, q7, [x0, #(128*3 + 32*\a)]
    ldp q6, q7, [x1, #(128*2 + 32*\d)]
    ldp q30, q31, [x2, #(128*0 + 32*\d)]
    mix \logic, 2,3, 30,31
    stp q16, q17, [x0, #(128*0 + 32*\b)]
    ldp q16, q17, [x1, #(128*3 + 32*\d)]
    ldp q30, q31, [x2, #(128*1 + 32*\d)]
    mix \logic, 4,5, 30,31
    stp q18, q19, [x0, #(128*1 + 32*\b)]
    ldp q18, q19, [x2, #(128*2 + 32*\d)]
    mix \logic, 6,7, 18,19
    stp q20, q21, [x0, #(128*2 + 32*\b)]
    ldp q20, q21, [x2, #(128*3 + 32*\d)]
    mix \logic, 16,17, 20,21
    stp q22, q23, [x0, #(128*3 + 32*\b)]
    stp q24, q25, [x0, #(128*0 + 32*\c)]
    stp q26, q27, [x0, #(128*1 + 32*\c)]
    stp q28, q29, [x0, #(128*2 + 32*\c)]
    stp q0, q1, [x0, #(128*3 + 32*\c)]
    stp q2, q3, [x0, #(128*0 + 32*\d)]
    stp q4, q5, [x0, #(128*1 + 32*\d)]
    stp q6, q7, [x0, #(128*2 + 32*\d)]
    stp q16, q17, [x0, #(128*3 + 32*\d)]
.endm

.macro adjacent logic
    .irp i, 0,4,8,12, 1,5,9,13, 2,6,10,14, 3,7,11,15
        ldp q0, q1, [x1, #(32*\i)]
        ldp q2, q3, [x2, #(32*\i)]
        mix \logic, 0,1, 2,3
        stp q0, q1, [x0, #(32*\i)]
    .endr
.endm

.macro leaf label, body:vararg
    .p2align 6
    nop
\label:
    nop
    nop
    movz x3, #16
1:
    \body
    add x1, x1, #512
    add x2, x2, #512
    add x0, x0, #512
    subs x3, x3, #1
    b.ne 1b
    ret
.endm

.macro mask name, logic
    .p2align 6
    .global accelerando_hot_\name\()_8192
    .type accelerando_hot_\name\()_8192,%function
accelerando_hot_\name\()_8192:
    eor x3, x0, x1
    eor x4, x0, x2
    tbnz x3, #6, 2f
    tbz x4, #6, 3f
    b .L01\@
2:
    tbz x4, #6, 4f
    b .L11\@
3:
    b .L00\@
4:
    b .L10\@

    leaf .L00\@, pipeline \logic,0,1,2,3
    leaf .L01\@, pipeline \logic,3,0,2,1
    leaf .L10\@, pipeline \logic,2,0,3,1
    leaf .L11\@, adjacent \logic
    .size accelerando_hot_\name\()_8192, .-accelerando_hot_\name\()_8192
.endm

mask xor, eor
mask and, and
mask or, orr
mask andnot, bic

.section .note.GNU-stack,"",%progbits
