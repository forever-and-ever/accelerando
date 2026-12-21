.pushsection .note.GNU-stack,"",@progbits
.popsection

// System V AMD64. RDI = bytes, RSI = length, RAX = validity.
.pushsection .text.accelerando_utf8,"ax",@progbits
.p2align 6
.Lhigh:
.rept 2
    .byte 128,128,128,128,128,128,128,128, 1,1,1,1,6,2,26,98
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
.Lones:   .fill 32,1,255
.Ltop:    .fill 32,1,240
.Llimit:  .fill 32,1,239
.Lfinish: .fill 29,1,255
          .byte 239,223,191

// Shift after masking: each high nibble becomes an independent index.
// max(avg(FF,b),c) is negative as a signed byte. Above EF, subtract one.
.macro window d
    vpand ymm6, ymm14, [rdi + \d]
    vpand ymm7, ymm14, [rdi + \d - 1]
    vpavgb ymm4, ymm13, [rdi + \d - 2]
    vpmaxub ymm4, ymm4, [rdi + \d - 3]
.endm

.macro mix slot
    vpsrlw ymm6, ymm6, 4
    vpsrlw ymm7, ymm7, 4
.if \slot == 1
    cmovb rdx, rax
.elseif \slot == 2
    cmova rdi, r8
.endif
    vpcmpgtb ymm4, ymm4, ymm15
    vpshufb ymm7, ymm9, ymm7
    vpshufb ymm3, ymm10, ymm3
    vpshufb ymm6, ymm11, ymm6
.if \slot == 1
    prefetcht0 [rdi + rdx]
.elseif \slot == 2
    sub rsi, 64
.endif
    vpand ymm6, ymm6, ymm7
    vpand ymm6, ymm6, ymm3
    vpaddb ymm6, ymm6, ymm4
    vpor ymm0, ymm0, ymm6
.endm

.macro tables
    vmovdqu ymm9, [rip + .Lhigh]
    vmovdqu ymm10, [rip + .Llow]
    vmovdqu ymm11, [rip + .Lcurrent]
    vmovdqu ymm12, [rip + .Lnibble]
    vmovdqu ymm13, [rip + .Lones]
    vmovdqu ymm14, [rip + .Ltop]
    vmovdqu ymm15, [rip + .Llimit]
.endm

.macro front
    vmovdqu ymm2, [rdi]
    vperm2i128 ymm1, ymm2, ymm2, 8
    vpalignr ymm3, ymm2, ymm1, 15
    vpalignr ymm4, ymm2, ymm1, 14
    vpalignr ymm5, ymm2, ymm1, 13
    vpand ymm7, ymm14, ymm3
    vpand ymm6, ymm14, ymm2
    vpavgb ymm4, ymm13, ymm4
    vpmaxub ymm4, ymm4, ymm5
    vpand ymm3, ymm12, ymm3
    mix 0
.endm

.macro verdict
    vpsubusb ymm4, ymm2, [rip + .Lfinish]
    vpor ymm0, ymm0, ymm4
    vptest ymm0, ymm0
    sete al
    vzeroupper
    ret
.endm

.global accelerando_utf8
.hidden accelerando_utf8
.type accelerando_utf8,@function
accelerando_utf8:
.Lraw:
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
    cmp rsi, 1600
    jb .Ltables
    mov rcx, rdi
    lea r8, [rdi + 1600]
.Lwarm:
    prefetcht0 [rcx]
    add rcx, 64
    cmp rcx, r8
    jb .Lwarm

.Ltables:
    mov edx, 1536
    tables
    lea r8, [rdi + rsi - 64]

    front
    window 32
    vpand ymm3, ymm12, [rdi + 31]
    mix 0
    add rdi, 64
    sub rsi, 64

.Lnext:
    window 0
    cmp rsi, 1600
    vpand ymm3, ymm12, [rdi - 1]
    mix 1
    add rdi, 64
    window -32
    cmp rdi, r8
    vpand ymm3, ymm12, [rdi - 33]
    mix 2
    ja .Lnext

    vmovdqu ymm2, [r8 + 32]
    verdict
.size accelerando_utf8,.-accelerando_utf8

.global accelerando_utf8_auto
.hidden accelerando_utf8_auto
.type accelerando_utf8_auto,@function
accelerando_utf8_auto:
    cmp rsi, 512
    jb .Lsmall
.Lascii:
    vmovdqu ymm0, [rdi]
    vmovdqu ymm1, [rdi + 32]
.irp pair,1,2,3,4,5,6,7
    vpor ymm0, ymm0, [rdi + 64*\pair]
    vpor ymm1, ymm1, [rdi + 64*\pair + 32]
.endr
    vpor ymm0, ymm0, ymm1
    vpmovmskb eax, ymm0
    cmp rax, 0
    ja .Lbrake
    sub rsi, 512
    je .Lyes
    add rdi, 512
    cmp rsi, 512
    jae .Lascii

    // Still below: neither LEA nor MOV changes the comparison.
    lea rdi, [rdi + rsi - 512]
    mov esi, 512
    jb .Lascii
.Lyes:
    mov eax, 1
    vzeroupper
    ret

.Lsmall:
    cmp rsi, 32
    jb .Lraw
    lea rcx, [rdi + rsi - 32]
    vmovdqu ymm0, [rdi]
    vpor ymm0, ymm0, [rcx]
    lea rdx, [rdi + 32]
    vpmovmskb eax, ymm0
    cmp rax, 0
    ja .Lcheck
    cmp rdx, rcx
    jae .Lyes
.Lpair:
    vpor ymm0, ymm0, [rdx]
    vpor ymm0, ymm0, [rcx - 32]
    add rdx, 32
    sub rcx, 32
    cmp rdx, rcx
    jb .Lpair
    vpmovmskb eax, ymm0
    cmp rax, 0
    je .Lyes

.Lcheck:
    cmp rsi, 128
    jae .Lraw
    cmp rsi, 35
    jb .Lraw
    xor eax, eax
    vpxor ymm0, ymm0, ymm0
    tables
    lea r8, [rdi + rsi - 32]
    front
.Lpiece:
    add rdi, 32
    cmp rdi, r8
    cmova rdi, r8
    window 0
    vpand ymm3, ymm12, [rdi - 1]
    mix 0
    jb .Lpiece
    vmovdqu ymm2, [rdi]
    verdict
.size accelerando_utf8_auto,.-accelerando_utf8_auto
.purgem window
.purgem mix
.purgem tables
.purgem front
.purgem verdict
.popsection
