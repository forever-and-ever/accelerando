#include "controls.S"
#include "../../../kernels/raid5/aarch64/rebuild256.S"
.text

/* Reorder whole chunks or interleave the four inputs as two subtrees. */
begin reverse, 256
    .irp pos, 224,192,160,128,96,64,32,0
    loads \pos
    fold \pos
    .endr
finish reverse, 256

begin zipper, 64
    .irp pos, 0,32
    ldp q0,q1,[x1,#\pos]
    ldp q2,q3,[x2,#\pos]
    eor v0.16b,v0.16b,v2.16b
    eor v1.16b,v1.16b,v3.16b
    ldp q2,q3,[x3,#\pos]
    ldp q4,q5,[x4,#\pos]
    eor v2.16b,v2.16b,v4.16b
    eor v3.16b,v3.16b,v5.16b
    eor v0.16b,v0.16b,v2.16b
    eor v1.16b,v1.16b,v3.16b
    stp q0,q1,[x0,#\pos]
    .endr
finish zipper, 64

.macro qword pos
    ldr q0,[x1,#\pos]
    ldr q1,[x2,#\pos]
    ldr q2,[x3,#\pos]
    ldr q3,[x4,#\pos]
    eor v0.16b,v0.16b,v1.16b
    eor v2.16b,v2.16b,v3.16b
    eor v0.16b,v0.16b,v2.16b
    str q0,[x0,#\pos]
.endm

.macro dword pos
    ldr d0,[x1,#\pos]
    ldr d1,[x2,#\pos]
    ldr d2,[x3,#\pos]
    ldr d3,[x4,#\pos]
    eor v0.8b,v0.8b,v1.8b
    eor v2.8b,v2.8b,v3.8b
    eor v0.8b,v0.8b,v2.8b
    str d0,[x0,#\pos]
.endm

/* Each pointer advances only through the first subdivision. */
begin halves, 32
    qword 0
    qword 2048
finish halves, 16

begin columns, 128
    .irp pos, 0,512,1024,1536,2048,2560,3072,3584
    qword \pos
    .endr
finish columns, 16

begin qdd, 32
    qword 0
    dword 16
    dword 24
finish qdd, 32

begin dqd, 64
    dword 0
    qword 32
    dword 8
    qword 16
    qword 48
finish dqd, 64

begin mixedptr, 64
    loads 0
    fold 0
    qword 32
    dword 48
    dword 56
finish mixedptr, 64, 2

/* Cross two output lanes twice; the extra operand cancels. */
begin braid, 32
    loads 0
    eor v0.16b,v0.16b,v1.16b
    eor v0.16b,v0.16b,v2.16b
    eor v0.16b,v0.16b,v4.16b
    eor v0.16b,v0.16b,v6.16b
    eor v0.16b,v0.16b,v1.16b
    eor v1.16b,v1.16b,v3.16b
    eor v1.16b,v1.16b,v5.16b
    eor v1.16b,v1.16b,v7.16b
    stp q0,q1,[x0]
finish braid, 32

/* Independent carried streams. No entry value reaches memory uncancelled. */
.macro path dst, reg
    eor \dst,\dst,\reg
    eor \dst,\dst,\reg
    eor \reg,\reg,\dst
.endm
begin twochains, 32
    loads 0
    path v0.16b,v24.16b
    path v1.16b,v25.16b
    fold 0
finish twochains, 32
begin fourchains, 64
    loads 0
    path v0.16b,v24.16b
    path v1.16b,v25.16b
    fold 0
    loads 32
    path v0.16b,v26.16b
    path v1.16b,v27.16b
    fold 32
finish fourchains, 64

/* Extra single writes cycle through three or five sectors, repaired below. */
.macro stripe name, slots
begin \name, 128
    loads 0
    .set loc,0
    .rept 24
    str q2,[x0,#loc]
    .set loc, (loc + 16) % (16 * \slots)
    .endr
    fold 0
    .irp pos, 32,64,96
    loads \pos
    fold \pos
    .endr
finish \name, 128
.endm
stripe stripe3, 3
stripe stripe5, 5

/* Rewrite partial parities; the stores are not read back. */
begin spill, 64
    .irp pos, 0,32
    loads \pos
    eor v16.16b,v0.16b,v2.16b
    eor v17.16b,v1.16b,v3.16b
    stp q16,q17,[x0,#\pos]
    fold \pos
    .endr
finish spill, 64

/* Change the loop's fetch phase without adding executed padding. */
.p2align 6
.space 52
.global skew
.type skew,%function
skew:
    mov x5,#32
1:
    .irp pos, 0,32,64,96
    loads \pos
    fold \pos
    .endr
finish skew, 128
.section .note.GNU-stack,"",%progbits
