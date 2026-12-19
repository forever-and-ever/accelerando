#include "controls.S"
.text

/* Change the branch period, not the data graph. */
.macro pairs name, stride
begin \name, \stride
    .set off, 0
    .rept (\stride / 32)
    loads off
    fold off
    .set off, off+32
    .endr
finish \name, \stride
.endm
pairs pair256, 256
pairs pair512, 512
pairs pair1024, 1024

/* Duplicate transfers, not results. */
.macro traffic name, reads, writes
begin \name, 128
    .irp offset, 0, 32, 64, 96
    .rept \reads
    loads \offset
    .endr
    fold \offset
    .rept (\writes - 1)
    stp q0, q1, [x0, #\offset]
    .endr
    .endr
finish \name, 128
.endm
traffic load2, 2, 1
traffic store2, 1, 2
traffic store4, 1, 4
traffic store8, 1, 8

/* Independent vector work vs. a loop-carried chain of the same length. */
.macro work name, serial, blocks
begin \name, 64
    .irp offset, 0, 32
    loads \offset
    fold \offset
    .rept \blocks
    .irp lane, v16.16b,v17.16b,v18.16b,v19.16b,v20.16b,v21.16b,v22.16b,v23.16b
    .if \serial
    eor v24.16b, v24.16b, v1.16b
    .else
    eor \lane, v0.16b, v1.16b
    .endif
    .endr
    .endr
    .endr
finish \name, 64
.endm
work fan8, 0, 1
work fan24, 0, 3
work chain8, 1, 1
work chain24, 1, 3

/* Recurrent address dependency vs. independent updates. */
begin serialptr, 32
    loads 0
    fold 0
    .rept 10
    add x1, x1, #1
    .endr
    add x1, x1, #22
    .irp reg, x0, x2, x3, x4
    add \reg, \reg, #32
    .endr
    subs x5, x5, #1
    b.ne 1b
    ret
.size serialptr, .-serialptr
