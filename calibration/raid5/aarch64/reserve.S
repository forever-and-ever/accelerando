#include "controls.S"
#include "../../../kernels/raid5/aarch64/rebuild256.S"
#include "compiler.S"
.text

/* Advance each pointer as soon as its last load has issued. */
begin cascade, 64
    .set lane,0
    .irp reg, x1,x2,x3,x4
    .if lane == 0
    ldp q0,q1,[\reg]
    ldp q2,q3,[\reg,#32]
    .else
    ldp q4,q5,[\reg]
    ldp q6,q7,[\reg,#32]
    eor v0.16b,v0.16b,v4.16b
    eor v1.16b,v1.16b,v5.16b
    eor v2.16b,v2.16b,v6.16b
    eor v3.16b,v3.16b,v7.16b
    .endif
    add \reg,\reg,#64
    .set lane,lane+1
    .endr
    stp q0,q1,[x0]
    stp q2,q3,[x0,#32]
    add x0,x0,#64
    subs x5,x5,#1
    b.ne 1b
    ret
.size cascade, .-cascade

begin halfsteps, 128
    .rept 2
    loads 0
    fold 0,1
    loads 32
    fold 32
    .irp ptr, x0,x1,x2,x3,x4
    add \ptr,\ptr,#64
    .endr
    .endr
    subs x5,x5,#1
    b.ne 1b
    ret
.size halfsteps, .-halfsteps

.macro column off
    ldr q0,[x4,#\off]
    ldr q1,[x2,#\off]
    eor v0.16b,v0.16b,v1.16b
    ldr q2,[x1,#\off]
    ldr q3,[x3,#\off]
    eor v2.16b,v2.16b,v3.16b
    eor v0.16b,v0.16b,v2.16b
    str q0,[x0,#\off]
.endm

/* Same lines, different order within each page quarter. */
begin transpose, 256
    .irp k, 0,16,32,48
    .irp pos, 0,1024,2048,3072
    column (\pos+\k)
    .endr
    .endr
finish transpose, 64
begin staggered, 256
    .irp k, 0,16,32,48
    .irp pos, 0,1024,2048,3072
    column (\pos+((\k+\pos/64)%64))
    .endr
    .endr
finish staggered, 64

.macro small off
    ldr d16,[x1,#\off]
    ldr d17,[x4,#\off]
    ldr d18,[x2,#\off]
    ldr d19,[x3,#\off]
    eor v16.8b,v16.8b,v17.8b
    eor v18.8b,v18.8b,v19.8b
    eor v16.8b,v16.8b,v18.8b
    str d16,[x0,#\off]
.endm
begin shuttle, 128
    .irp pos, 0,64
    small \pos
    column (\pos+16)
    loads (\pos+32)
    small (\pos+8)
    fold (\pos+32),1
    .endr
finish shuttle, 128

begin octaves, 64
    .irp pos, 0,16,32,48,8,24,40,56
    small \pos
    .endr
finish octaves, 64

/* Keep a complete pair live across the next input group. */
begin late, 128
    .irp pos, 0,64
    loads \pos
    eor v16.16b,v0.16b,v2.16b
    eor v17.16b,v1.16b,v3.16b
    eor v18.16b,v4.16b,v6.16b
    eor v19.16b,v5.16b,v7.16b
    loads (\pos+32)
    eor v16.16b,v16.16b,v18.16b
    eor v17.16b,v17.16b,v19.16b
    fold (\pos+32)
    stp q16,q17,[x0,#\pos]
    .endr
finish late, 128

/* Recompute and overwrite half of the outputs. */
begin twophase, 128
    .irp pos, 0,32,64,96,0,64
    loads \pos
    fold \pos,1
    .endr
finish twophase, 128

/* Dead writes through staggered and triangular regions. */
begin herringbone, 128
    loads 0
    .rept 4
    .irp pos, 0,32,64,64,32,0
    str q4,[x0,#\pos]
    .endr
    .endr
    fold 0
    .irp pos, 32,64,96
    loads \pos
    fold \pos
    .endr
finish herringbone, 128
begin triangle, 128
    loads 0
    .irp pos, 0,32,64,96,0,32,64,0,32,0
    stp q6,q7,[x0,#\pos]
    .endr
    fold 0
    .irp pos, 32,64,96
    loads \pos
    fold \pos
    .endr
finish triangle, 128

/* The carried value reaches an output only in cancelling pairs. */
begin crossfeed, 32
    loads 0
    eor v24.16b,v24.16b,v3.16b
    eor v0.16b,v0.16b,v24.16b
    eor v24.16b,v24.16b,v7.16b
    eor v0.16b,v0.16b,v24.16b
    eor v0.16b,v0.16b,v7.16b
    fold 0
finish crossfeed, 32

begin fork, 64
    .irp pos, 0,32
    loads \pos
    .irp v, v16.16b,v17.16b,v18.16b,v19.16b,v20.16b,v21.16b
    eor \v,\v,v2.16b
    eor \v,\v,v4.16b
    .endr
    fold \pos,1
    .endr
finish fork, 64

begin coupled, 64
    .irp pos, 0,32
    loads \pos
    eor v24.16b,v25.16b,v4.16b
    eor v25.16b,v24.16b,v6.16b
    eor v1.16b,v1.16b,v25.16b
    eor v1.16b,v1.16b,v25.16b
    fold \pos,1
    .endr
finish coupled, 64

/* One pointer is a chain; the other four advance independently. */
begin skate, 64
    .irp pos, 0,32
    loads \pos
    fold (\pos/2)
    .rept 4
    add x0,x0,#4
    .endr
    .endr
    .irp ptr, x1,x2,x3,x4
    add \ptr,\ptr,#64
    .endr
    add x0,x0,#32
    subs x5,x5,#1
    b.ne 1b
    ret
.size skate, .-skate
