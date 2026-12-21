.pushsection .note.GNU-stack,"",@progbits
.popsection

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
.Lthree:  .fill 32,1,31
.Ltop:    .fill 32,1,240
.Lsign:   .fill 32,1,128
.Lfinish: .fill 29,1,255
          .byte 239,223,191

// Shift after masking: each high nibble becomes an independent index.
// The averages put b >= E0 and c >= F0 in the sign bits of YMM4,5.
.macro window d
    vpand ymm7, ymm14, [rdi + \d - 1]
    vpand ymm6, ymm14, [rdi + \d]
    vpavgb ymm4, ymm13, [rdi + \d - 2]
    vpavgb ymm5, ymm12, [rdi + \d - 3]
.endm

// One scalar operation per four vector instructions in the loop.
.macro mix slot
    vpsrlw ymm6, ymm6, 4
    vpsrlw ymm7, ymm7, 4
    vpshufb ymm7, ymm9, ymm7
.if \slot == 1
    cmovb rdx, rax
.elseif \slot == 2
    cmova rdi, r8
.endif
    vpshufb ymm3, ymm10, ymm3
    vpshufb ymm6, ymm11, ymm6
    vpor ymm4, ymm4, ymm5
    vpand ymm6, ymm6, ymm7
.if \slot == 1
    prefetcht0 [rdi + rdx]
.elseif \slot == 2
    sub rsi, 64
.endif
    vpand ymm4, ymm15, ymm4
    vpand ymm6, ymm6, ymm3
    vpxor ymm6, ymm6, ymm4
    vpor ymm0, ymm0, ymm6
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
    cmp rsi, 4160
    jb .Ltables
    mov rcx, rdi
    lea r8, [rdi + 4160]
.Lwarm:
    prefetcht0 [rcx]
    add rcx, 64
    cmp rcx, r8
    jb .Lwarm

.Ltables:
    mov edx, 4096
    vmovdqu ymm9, [rip + .Lhigh]
    vmovdqu ymm10, [rip + .Llow]
    vmovdqu ymm11, [rip + .Lcurrent]
    vmovdqu ymm12, [rip + .Lnibble]
    vmovdqu ymm13, [rip + .Lthree]
    vmovdqu ymm14, [rip + .Ltop]
    vmovdqu ymm15, [rip + .Lsign]
    lea r8, [rdi + rsi - 64]

    vmovdqu ymm2, [rdi]
    vperm2i128 ymm1, ymm2, ymm2, 8
    vpalignr ymm3, ymm2, ymm1, 15
    vpalignr ymm4, ymm2, ymm1, 14
    vpalignr ymm5, ymm2, ymm1, 13
    vpand ymm7, ymm14, ymm3
    vpand ymm6, ymm14, ymm2
    vpavgb ymm4, ymm13, ymm4
    vpavgb ymm5, ymm12, ymm5
    vpand ymm3, ymm12, ymm3
    mix 0
    window 32
    vpand ymm3, ymm12, [rdi + 31]
    mix 0
    add rdi, 64
    sub rsi, 64

.Lnext:
    window 0
    cmp rsi, 4160
    vpand ymm3, ymm12, [rdi - 1]
    mix 1
    add rdi, 64
    window -32
    cmp rdi, r8
    vpand ymm3, ymm12, [rdi - 33]
    mix 2
    ja .Lnext

    vmovdqu ymm2, [r8 + 32]
    vpsubusb ymm4, ymm2, [rip + .Lfinish]
    vpor ymm0, ymm0, ymm4
    vptest ymm0, ymm0
    sete al
    vzeroupper
    ret
.size accelerando_utf8,.-accelerando_utf8
.purgem window
.purgem mix
.popsection
