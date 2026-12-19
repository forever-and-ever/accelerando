#include "controls.S"
#include "../../../kernels/raid5/aarch64/rebuild256.S"
#include "gcc.S"
.text

/* Symmetric recurrence vs. one late lane with separately issued stores. */
.macro relay dst,a,b,r
    eor \r,\r,\a
    eor \dst,\dst,\r
    eor \r,\r,\b
    eor \dst,\dst,\r
    eor \dst,\dst,\b
.endm
.macro low
    eor v0.16b,v0.16b,v2.16b
    eor v0.16b,v0.16b,v4.16b
    eor v0.16b,v0.16b,v6.16b
.endm
.macro high
    eor v1.16b,v1.16b,v3.16b
    eor v1.16b,v1.16b,v5.16b
    eor v1.16b,v1.16b,v7.16b
.endm
begin symmetry, 32
    loads 0
    relay v0.16b,v3.16b,v7.16b,v24.16b
    relay v1.16b,v2.16b,v6.16b,v25.16b
    fold 0
finish symmetry, 32
begin divided, 32
    loads 0
    relay v0.16b,v3.16b,v7.16b,v24.16b
    low
    high
    str q0,[x0]
    str q1,[x0,#16]
finish divided, 32

.macro knot name, early, split
begin \name, 32
    loads 0
    .if \early
    high
    .endif
    eor v0.16b,v0.16b,v24.16b
    eor v0.16b,v0.16b,v24.16b
    eor v24.16b,v24.16b,v0.16b
    low
    .if !\early
    high
    .endif
    .if \split
    str q0,[x0]
    str q1,[x0,#16]
    .else
    stp q0,q1,[x0]
    .endif
finish \name, 32
.endm
knot lead,1,0
knot trail,0,0
knot unpaired,0,1

/* A recurrence on alternating chunks. */
begin echo, 64
    loads 0
    relay v0.16b,v3.16b,v7.16b,v24.16b
    fold 0
    loads 32
    fold 32,1
finish echo, 64

.macro narrow off
    ldr d0,[x3,#\off]
    ldr d1,[x4,#\off]
    eor v0.8b,v1.8b,v0.8b
    ldr d2,[x2,#\off]
    ldr d3,[x1,#\off]
    eor v2.8b,v2.8b,v3.8b
    eor v0.8b,v2.8b,v0.8b
    str d0,[x0,#\off]
.endm
begin mosaic, 128
    .irp pos, 0,8,16,24,64,72,96,104
    narrow \pos
    .endr
    loads 32
    fold 32,1
    .irp pos, 80,88,112,120
    narrow \pos
    .endr
finish mosaic, 128

begin pendulum, 64
    .irp pos, 0,2048,8,2056,16,2064,24,2072
    narrow \pos
    .endr
finish pendulum, 32

/* Mix vector widths at the same store. Each D comes from the low half
   of a Q result. An ordinary Q store completes the output. */
begin rake, 128
    .irp pos, 0,32,64,96
    loads \pos
    low
    high
    str d0,[x0,#\pos]
    str d1,[x0,#(\pos+16)]
    stp q0,q1,[x0,#\pos]
    .endr
finish rake, 128

begin scatter, 1024
    .irp pos, 0,512,64,576,128,640,192,704,256,768,320,832,384,896,448,960
    loads \pos
    fold \pos,1
    loads (\pos+32)
    fold (\pos+32)
    .endr
finish scatter, 1024

/* Keep two output pairs in flight across load and store groups. */
begin horizon, 128
    .irp pos, 0,64
    loads \pos
    high
    low
    ldp q16,q17,[x1,#(\pos+32)]
    ldp q18,q19,[x3,#(\pos+32)]
    eor v16.16b,v16.16b,v18.16b
    eor v17.16b,v17.16b,v19.16b
    stp q0,q1,[x0,#\pos]
    ldp q0,q1,[x2,#(\pos+32)]
    ldp q2,q3,[x4,#(\pos+32)]
    eor v0.16b,v16.16b,v0.16b
    eor v1.16b,v17.16b,v1.16b
    eor v0.16b,v0.16b,v2.16b
    eor v1.16b,v1.16b,v3.16b
    stp q0,q1,[x0,#(\pos+32)]
    .endr
finish horizon, 128

/* Four latency chains independent of output. */
begin ladder, 32
    loads 0
    .irp reg, v16.16b,v17.16b,v18.16b,v19.16b
    eor \reg,\reg,v2.16b
    eor \reg,\reg,v6.16b
    eor \reg,\reg,v4.16b
    .endr
    fold 0
finish ladder, 32

begin evenodd, 128
    .irp pos, 0,64,32,96
    loads \pos
    high
    str q1,[x0,#(\pos+16)]
    low
    str q0,[x0,#\pos]
    .endr
finish evenodd, 128

begin redistribute, 128
    loads 0
    .irp pos, 0,32,64,96,64,32,0,96
    stp q0,q1,[x0,#\pos]
    .endr
    fold 0
    .irp pos, 32,64,96
    loads \pos
    fold \pos
    .endr
finish redistribute, 128
