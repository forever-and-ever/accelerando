/* Inline, 0..31 bytes. RDX = base, RCX = length, RAX = first escape.
   Stay in YMM16–19 so the caller need not clear YMM0–15. */
61:
    movabsq $0x00003d0003000000, %rax
    vpbroadcastq %rax, %ymm16
    movl $31, %eax
    vpbroadcastb %eax, %ymm17
    movl $-1, %eax
    bzhil %ecx, %eax, %eax
    kmovd %eax, %k1
    vmovdqu8 (%rdx), %ymm18{%k1}{z}
    vpsubusb %ymm17, %ymm18, %ymm18
    vpshufb %ymm18, %ymm16, %ymm19
    vpcmpeqb %ymm18, %ymm19, %k1
    kmovd %k1, %eax
    bsfl %eax, %eax
62:
    .pushsection .accelerando.json,"",@progbits
    .quad 61b,62b
    .popsection
