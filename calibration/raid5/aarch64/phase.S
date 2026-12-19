#include "controls.S"
.text

/* Permutations of the same 32 vector positions, with the same register graph. */
.macro phase name, gap, step, mode
begin \name, 512
    .irp k, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .if \mode == 0
    .set pos, (\k / 4)*\gap + (\k % 4)*16
    .else
    .set pos, (\k % 8)*\gap + ((\k / 8 + (\mode-1)*\k) % 4)*16
    .endif
    ldr q0,[x1,#pos]
    ldr q1,[x2,#pos]
    ldr q2,[x3,#pos]
    ldr q3,[x4,#pos]
    eor v0.16b,v0.16b,v1.16b
    eor v2.16b,v2.16b,v3.16b
    eor v0.16b,v0.16b,v2.16b
    str q0,[x0,#pos]
    .endr
finish \name, \step
.endm
phase linear, 64, 512, 0
phase fixed, 64, 512, 1
phase stagger, 64, 512, 2
phase block, 512, 64, 0
phase farfixed, 512, 64, 1
phase farstagger, 512, 64, 2

.macro cancel lane, chain
    eor \lane,\lane,\chain
    eor \lane,\lane,\chain
    eor \chain,\chain,\lane
.endm

.macro cross name, n, chains
begin \name, 32
    loads 0
    .rept \n
    ldp q16,q17,[x1]
    .endr
    cancel v0.16b,v24.16b
    .if \chains == 2
    cancel v1.16b,v25.16b
    .endif
    fold 0
finish \name, 32
.endm
.irp k, 0,2,4,6,8,10,12
cross one\k, \k, 1
cross two\k, \k, 2
.endr
