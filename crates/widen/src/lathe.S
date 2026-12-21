// RDI source, RSI elements, RDX aligned destination. AT&T syntax.
.text
.macro lathe tag, op, step, count
.p2align 6
.globl lathe_\tag
.hidden lathe_\tag
.type lathe_\tag,@function
lathe_\tag:
1:
    \op          (%rdi), %ymm0
    \op     \step(%rdi), %ymm1
    \op (2*\step)(%rdi), %ymm2
    \op (3*\step)(%rdi), %ymm3
    vmovdqa %ymm0,   (%rdx)
    vmovdqa %ymm1, 32(%rdx)
    vmovdqa %ymm2, 64(%rdx)
    vmovdqa %ymm3, 96(%rdx)
    addq $(4*\step), %rdi
    addq $128, %rdx
    subq $\count, %rsi
    jne 1b
    vzeroupper
    ret
.size lathe_\tag, .-lathe_\tag
.endm

lathe  u8_16, vpmovzxbw, 16, 64
lathe  i8_16, vpmovsxbw, 16, 64
lathe  u8_32, vpmovzxbd,  8, 32
lathe  i8_32, vpmovsxbd,  8, 32
lathe u16_32, vpmovzxwd, 16, 32
lathe i16_32, vpmovsxwd, 16, 32
lathe  u8_64, vpmovzxbq,  4, 16
lathe  i8_64, vpmovsxbq,  4, 16
lathe u16_64, vpmovzxwq,  8, 16
lathe i16_64, vpmovsxwq,  8, 16
lathe u32_64, vpmovzxdq, 16, 16
lathe i32_64, vpmovsxdq, 16, 16

.section .note.GNU-stack,"",@progbits
