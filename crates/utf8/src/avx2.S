// System V AMD64. RDI = bytes, RSI = length, RAX = validity.
.pushsection .text.accelerando_utf8,"ax",@progbits
.p2align 6
.Lhigh:
.rept 2
    .byte 1,1,1,1,1,1,1,1, 128,128,128,128,6,2,26,98
.endr
.Llow:
.rept 2
    .byte 175,135,131,131,195,227,227,227, 227,227,227,227,227,243,227,227
.endr
.Lcurrent:
.rept 2
    .byte 2,2,2,2,2,2,2,2, 173,205,213,213,2,2,2,2
.endr
.Lnibble: .fill 32,1,15
.Lthree:  .fill 32,1,96
.Lfour:   .fill 32,1,112
.Lsign:   .fill 32,1,128
.Lfinish: .fill 29,1,255
          .byte 239,223,191

// YMM2 is the current window, YMM3–5 are one, two and three bytes
// behind. Stagger the scalar work among groups of four vector ops.
.macro mix slot
    vpsrlw ymm6, ymm2, 4
    vpsrlw ymm7, ymm3, 4
    vpand ymm6, ymm12, ymm6
    vpsubusb ymm4, ymm4, ymm13
.if \slot == 1
    cmovb rdx, rax
.elseif \slot == 2
    cmp rdi, r8
.endif
    vpsubusb ymm5, ymm5, ymm14
    vpand ymm7, ymm12, ymm7
    vpand ymm3, ymm12, ymm3
    vpshufb ymm6, ymm11, ymm6
.if \slot == 1
    prefetcht0 [rdi + rdx]
.elseif \slot == 2
    cmova rdi, r8
.endif
    vpshufb ymm7, ymm9, ymm7
    vpshufb ymm3, ymm10, ymm3
    vpor ymm4, ymm4, ymm5
    vpand ymm6, ymm6, ymm7
.if \slot == 2
    sub rsi, 64
.endif
    vpand ymm4, ymm15, ymm4
    vpand ymm6, ymm6, ymm3
    vpxor ymm6, ymm6, ymm4
    vpor ymm0, ymm0, ymm6
.endm

.macro second
    vmovdqu ymm2, [rdi + 32]
    vmovdqu ymm3, [rdi + 31]
    vmovdqu ymm4, [rdi + 30]
    vmovdqu ymm5, [rdi + 29]
.endm

.global accelerando_utf8
.hidden accelerando_utf8
.type accelerando_utf8,@function
accelerando_utf8:
    xor eax, eax
    vpxor ymm0, ymm0, ymm0
    cmp rsi, 128
    jae .Lready

    mov rcx, rsi
    mov rsi, rdi
    lea rdi, [rsp - 128]
    vmovdqu [rdi], ymm0
    vmovdqu [rdi + 32], ymm0
    vmovdqu [rdi + 64], ymm0
    vmovdqu [rdi + 96], ymm0
    rep movsb
    lea rdi, [rsp - 128]
    mov esi, 128

.Lready:
    cmp rsi, 3136
    jb .Ltables
    mov rcx, rdi
    lea r8, [rdi + 3136]
.Lwarm:
    prefetcht0 [rcx]
    add rcx, 64
    cmp rcx, r8
    jb .Lwarm

.Ltables:
    mov edx, 3072
    vmovdqa ymm9, [rip + .Lhigh]
    vmovdqa ymm10, [rip + .Llow]
    vmovdqa ymm11, [rip + .Lcurrent]
    vmovdqa ymm12, [rip + .Lnibble]
    vmovdqa ymm13, [rip + .Lthree]
    vmovdqa ymm14, [rip + .Lfour]
    vmovdqa ymm15, [rip + .Lsign]
    lea r8, [rdi + rsi - 64]

    vmovdqu ymm2, [rdi]
    vperm2i128 ymm1, ymm2, ymm2, 8
    vpalignr ymm3, ymm2, ymm1, 15
    vpalignr ymm4, ymm2, ymm1, 14
    vpalignr ymm5, ymm2, ymm1, 13
    mix 0
    second
    mix 0
    add rdi, 64
    sub rsi, 64

.Lnext:
    vmovdqu ymm2, [rdi]
    vmovdqu ymm3, [rdi - 1]
    vmovdqu ymm4, [rdi - 2]
    vmovdqu ymm5, [rdi - 3]
    cmp rsi, 3136
    mix 1
    second
    add rdi, 64
    mix 2
    ja .Lnext

    vpsubusb ymm4, ymm2, [rip + .Lfinish]
    vpor ymm0, ymm0, ymm4
    vptest ymm0, ymm0
    sete al
    vzeroupper
    ret
.size accelerando_utf8,.-accelerando_utf8
.purgem second
.purgem mix
.popsection
