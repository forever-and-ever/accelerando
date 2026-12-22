.text
.macro begin name
    .p2align 6
    .global xor256_\name
    .type xor256_\name,%function
xor256_\name:
.endm

.macro finish name
    ret
    .size xor256_\name, .-xor256_\name
.endm

.macro scalar name
    begin \name
    ldp x3, x4, [x1]
    ldp x5, x6, [x2]
    ldp x7, x8, [x1,#16]
    .ifc \name,split
    ldr x9, [x2,#16]
    ldr x10, [x2,#24]
    .else
    ldp x9, x10, [x2,#16]
    .endif
    eor x3, x3, x5
    eor x4, x4, x6
    eor x7, x7, x9
    eor x8, x8, x10
    stp x3, x4, [x0]
    stp x7, x8, [x0,#16]
    finish \name
.endm

scalar scalar
scalar split

begin mixed
    ldr q0, [x1]
    ldr q1, [x2]
    ldp x3, x4, [x1,#16]
    ldp x5, x6, [x2,#16]
    eor v0.16b, v0.16b, v1.16b
    eor x3, x3, x5
    eor x4, x4, x6
    str q0, [x0]
    stp x3, x4, [x0,#16]
finish mixed

begin neon
    ldr q0, [x1]
    ldr q1, [x2]
    ldr q2, [x1,#16]
    ldr q3, [x2,#16]
    eor v0.16b, v0.16b, v1.16b
    eor v2.16b, v2.16b, v3.16b
    str q0, [x0]
    str q2, [x0,#16]
finish neon

.section .note.GNU-stack,"",%progbits
