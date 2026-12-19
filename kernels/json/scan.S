/* System V AMD64. RDI addresses RSI bytes. AVX2; BMI2 + AVX-512BW/VL for 1..31. */
.text
.p2align 5
.globl accelerando_json_prefix
.hidden accelerando_json_prefix
.type accelerando_json_prefix,@function
accelerando_json_prefix:
.cfi_startproc
    movabsq $0x00003d0003000000, %rax
    vmovq %rax, %xmm0
    vpbroadcastq %xmm0, %ymm0
    movl $31, %eax
    vmovd %eax, %xmm1
    vpbroadcastb %xmm1, %ymm1
    xorl %eax, %eax
    subq $32, %rsi
    jb .Lshort
1:
    vmovdqu (%rdi,%rax), %ymm2
.Lclassify:
    vpsubusb %ymm1, %ymm2, %ymm2
    vpshufb %ymm2, %ymm0, %ymm3
    vpcmpeqb %ymm2, %ymm3, %ymm3
    vpmovmskb %ymm3, %edx
    testl %edx, %edx
    jnz 2f
    cmpq %rsi, %rax
    je 3f
    addq $32, %rax
    cmpq %rax, %rsi
    cmovbq %rsi, %rax
    jmp 1b
2:
    bsfl %edx, %edx
    addq %rdx, %rax
    jmp 4f
3:
    addq $32, %rax
    jmp 4f
.Lshort:
    addq $32, %rsi
    je 4f
    movl $-1, %edx
    bzhil %esi, %edx, %edx
    kmovd %edx, %k1
    vmovdqu8 (%rdi), %ymm2{%k1}{z}
    /* The first inactive byte is zero: a sentinel at the slice end. */
    jmp .Lclassify
4:
    vzeroupper
    ret
.cfi_endproc
.size accelerando_json_prefix, .-accelerando_json_prefix
.section .note.GNU-stack,"",@progbits
.text
