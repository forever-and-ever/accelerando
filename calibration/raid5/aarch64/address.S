#include "controls.S"
.text

/* Vary only the immediates. Each loop produces eight complete vectors. */
.macro layout name, step, offsets:vararg
begin \name, 128
    .irp pos, \offsets
    ldr q0,[x1,#\pos]
    ldr q1,[x2,#\pos]
    ldr q2,[x3,#\pos]
    ldr q3,[x4,#\pos]
    eor v0.16b,v0.16b,v1.16b
    eor v2.16b,v2.16b,v3.16b
    eor v0.16b,v0.16b,v2.16b
    str q0,[x0,#\pos]
    .endr
finish \name, \step
.endm
layout adjacent, 128, 0,16,32,48,64,80,96,112
layout evens, 128, 0,32,64,96,16,48,80,112
layout alternating, 128, 0,64,16,80,32,96,48,112
layout duo, 64, 0,2048,16,2064,32,2080,48,2096
layout duolong, 64, 0,16,32,48,2048,2064,2080,2096
layout quartet, 32, 0,1024,2048,3072,16,1040,2064,3088
layout quartlong, 32, 0,16,1024,1040,2048,2064,3072,3088
layout octet, 16, 0,512,1024,1536,2048,2560,3072,3584

.macro rotate name, slots, paired=0
begin \name, 128
    loads 0
    .set loc,0
    .rept (24 / (1 + \paired))
    .if \paired
    stp q2,q3,[x0,#loc]
    .else
    str q2,[x0,#loc]
    .endif
    .set loc, (loc + (1 + \paired)*16) % (16 * \slots)
    .endr
    fold 0
    .irp pos, 32,64,96
    loads \pos
    fold \pos
    .endr
finish \name, 128
.endm
.irp slots, 1,2,4,6,7,8
rotate rotate\slots, \slots
.endr
.irp slots, 2,4,6,8
rotate repack\slots, \slots, 1
.endr
