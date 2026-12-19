#include "controls.S"
.text

.macro linear name, stride, width, a,b,c,d, first,second,third,fourth
begin \name, \stride
    .set off,0
    .rept (\stride/\width)
    ldr \a,[x1,#off]
    ldr \b,[x4,#off]
    ldr \c,[x2,#off]
    ldr \d,[x3,#off]
    eor \first,\first,\second
    eor \third,\third,\fourth
    eor \first,\first,\third
    str \a,[x0,#off]
    .set off,off+\width
    .endr
finish \name, \stride
.endm
.irp size, 16,32,64,128,256
linear d\size,\size,8,d16,d17,d18,d19,v16.8b,v17.8b,v18.8b,v19.8b
linear q\size,\size,16,q16,q17,q18,q19,v16.16b,v17.16b,v18.16b,v19.16b
.endr

/* Same EOR count, different recurrence and store dependence. */
.macro pulse name, stride, mode
begin \name, \stride
    .set off,0
    .rept (\stride/32)
    loads off
    .if \mode == 1
    eor v24.16b,v1.16b,v3.16b
    .else
    eor v24.16b,v24.16b,v3.16b
    .endif
    .if \mode == 2
    eor v16.16b,v0.16b,v24.16b
    eor v24.16b,v24.16b,v7.16b
    eor v16.16b,v16.16b,v24.16b
    eor v16.16b,v16.16b,v7.16b
    .else
    eor v0.16b,v0.16b,v24.16b
    eor v24.16b,v24.16b,v7.16b
    eor v0.16b,v0.16b,v24.16b
    eor v0.16b,v0.16b,v7.16b
    .endif
    fold off
    .set off,off+32
    .endr
finish \name, \stride
.endm
.irp size, 32,64,128,256
pulse feed\size,\size,0
pulse cut\size,\size,1
pulse dead\size,\size,2
.endr
