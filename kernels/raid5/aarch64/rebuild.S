/* AAPCS64. X0 = output, X1..X4 = inputs. */
.text
.p2align 6
.global rebuild
.type rebuild,%function
rebuild:
    mov x5, #64
.Lline:
    .irp off, 0, 32
    ldp q0, q1, [x1, #\off]
    ldp q2, q3, [x2, #\off]
    ldp q4, q5, [x3, #\off]
    ldp q6, q7, [x4, #\off]
    eor v0.16b, v0.16b, v2.16b
    eor v1.16b, v1.16b, v3.16b
    eor v0.16b, v0.16b, v4.16b
    eor v1.16b, v1.16b, v5.16b
    eor v0.16b, v0.16b, v6.16b
    eor v1.16b, v1.16b, v7.16b
    stp q0, q1, [x0, #\off]
    .endr
    .irp reg, x0, x1, x2, x3, x4
    add \reg, \reg, #64
    .endr
    subs x5, x5, #1
    b.ne .Lline
.global rebuild_end
.hidden rebuild_end
rebuild_end:
    ret
.size rebuild, .-rebuild
.section .note.GNU-stack,"",%progbits
