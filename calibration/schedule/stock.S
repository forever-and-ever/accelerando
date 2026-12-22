/* Clang 23.1.7 --target=aarch64-linux-gnu -mcpu=neoverse-v3 -ffreestanding -O3 -c stock.c */
.text
.p2align 6
.global xor256_stock
.type xor256_stock,%function
xor256_stock:
    ldp q0, q1, [x1]
    ldp q2, q3, [x2]
    eor v1.16b, v3.16b, v1.16b
    eor v0.16b, v2.16b, v0.16b
    stp q0, q1, [x0]
    ret
.size xor256_stock, .-xor256_stock
.section .note.GNU-stack,"",%progbits
