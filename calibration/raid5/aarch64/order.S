#include "controls.S"
.text

/* Separate memory instruction count from transfer count. */
.macro split name, load, store, dup=1
begin \name, 128
    .irp pos, 0,32,64,96
    .rept \dup
    .if \load
    loads \pos
    .else
    ldr q0, [x1, #\pos]
    ldr q1, [x1, #(\pos+16)]
    ldr q2, [x2, #\pos]
    ldr q3, [x2, #(\pos+16)]
    ldr q4, [x3, #\pos]
    ldr q5, [x3, #(\pos+16)]
    ldr q6, [x4, #\pos]
    ldr q7, [x4, #(\pos+16)]
    .endif
    .endr
    eor v0.16b, v0.16b, v2.16b
    eor v1.16b, v1.16b, v3.16b
    eor v0.16b, v0.16b, v4.16b
    eor v1.16b, v1.16b, v5.16b
    eor v0.16b, v0.16b, v6.16b
    eor v1.16b, v1.16b, v7.16b
    .if \store
    stp q0, q1, [x0, #\pos]
    .else
    str q0, [x0, #\pos]
    str q1, [x0, #(\pos+16)]
    .endif
    .endr
finish \name, 128
.endm
split pairload, 1, 0
split pairstore, 0, 1
split twoload, 0, 0, 2

begin split128, 128
    .irp pos, 0,32,64,96
    loads \pos
    fold \pos
    .endr
finish split128, 128, 4

/* Identical operations and register graph, only store addresses differ.
   Early stores are dead; the final four write the true result. */
.macro staged off, a,b,lo,hi
    ldp \a, \b, [x1, #\off]
    ldp q16, q17, [x2, #\off]
    ldp q18, q19, [x3, #\off]
    ldp q20, q21, [x4, #\off]
    eor \lo, \lo, v16.16b
    eor \hi, \hi, v17.16b
    eor \lo, \lo, v18.16b
    eor \hi, \hi, v19.16b
    eor \lo, \lo, v20.16b
    eor \hi, \hi, v21.16b
.endm
.macro burst name, copies, step
begin \name, 128
    staged 0,q0,q1,v0.16b,v1.16b
    staged 32,q2,q3,v2.16b,v3.16b
    staged 64,q4,q5,v4.16b,v5.16b
    staged 96,q6,q7,v6.16b,v7.16b
    .set addr,0
    .rept ((\copies - 1) * 4)
    stp q0,q1,[x0,#addr]
    .set addr, (addr+\step)%128
    .endr
    stp q0,q1,[x0,#0]
    stp q2,q3,[x0,#32]
    stp q4,q5,[x0,#64]
    stp q6,q7,[x0,#96]
finish \name, 128
.endm
burst group4, 4, 0
burst spread4, 4, 32
burst spread8, 8, 32
burst twice, 2, 0
burst separate, 2, 64
burst burst, 8, 0
burst burstwide, 8, 64

.macro singles name, repeats
begin \name, 128
    .irp pos, 0,32,64,96
    loads \pos
    fold \pos
    .rept (\repeats-1)
    str q0,[x0,#\pos]
    str q1,[x0,#(\pos+16)]
    .endr
    .endr
finish \name, 128
.endm
singles flood, 8
singles twostore, 2

/* Use a carried input twice so it cancels. */
.macro recur name, n, padding
begin \name, 64
    .irp pos, 0,32
    loads \pos
    .rept \n
    eor v24.16b, v24.16b, v0.16b
    .endr
    eor v0.16b, v0.16b, v24.16b
    eor v0.16b, v0.16b, v24.16b
    fold \pos
    .endr
    .rept \padding
    add x0,x0,#0
    .endr
finish \name, 64
.endm
recur serial64, 2, 0
recur onechain, 1, 0
recur zeros, 0, 16
