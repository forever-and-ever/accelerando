// Append to avx2.S. Both entries share the tables and the last loop.
.pushsection .text.accelerando_utf8,"ax",@progbits
.macro quartet src, d
    vpand ymm6, ymm14, [\src + \d]
    vpand ymm7, ymm14, [\src + \d - 1]
    vpavgb ymm4, ymm13, [\src + \d - 2]
    vpmaxub ymm4, ymm4, [\src + \d - 3]
.endm

.macro classify part
    vpsrlw ymm6, ymm6, 4
    vpsrlw ymm7, ymm7, 4
.if \part == 1
    lea r10, [rdx + 64]
.elseif \part == 2
    add r9, 64
.elseif \part == 3
    add rdx, 64
.elseif \part == 4
    add rcx, 64
.endif
    vpcmpgtb ymm4, ymm4, ymm15
    vpshufb ymm7, ymm9, ymm7
    vpshufb ymm3, ymm10, ymm3
    vpshufb ymm6, ymm11, ymm6
.if \part == 1
    cmovb r9, rdx
.elseif \part == 2
    add rdi, 64
.elseif \part == 4
    sub rsi, 64
.endif
    vpand ymm6, ymm6, ymm7
    vpand ymm6, ymm6, ymm3
    vpaddb ymm6, ymm6, ymm4
    vpor ymm0, ymm0, ymm6
.endm

.global accelerando_utf8_dual
.hidden accelerando_utf8_dual
.type accelerando_utf8_dual,@function
accelerando_utf8_dual:
    cmp rsi, 32768
    jb .Lraw
    xor eax, eax
    vpxor ymm0, ymm0, ymm0
    lea r8, [rdi + rsi - 64]
    lea rcx, [rdi + rsi - 3584]
    sub rsi, 3521
    shr rsi, 7
    shl rsi, 6
    sub rcx, rsi
    lea r9, [rdi + 1856]
    lea rdx, [rcx + 1792]

    // Include the three predecessors at the second front.
.irp k,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28
    prefetcht0 [rdi + 64*\k]
    prefetcht0 [rcx + 64*\k - 64]
.endr

    vmovdqu ymm9, [rip + .Lhigh]
    vmovdqu ymm10, [rip + .Llow]
    vmovdqu ymm11, [rip + .Lcurrent]
    vmovdqu ymm12, [rip + .Lnibble]
    vmovdqu ymm13, [rip + .Lones]
    vmovdqu ymm14, [rip + .Ltop]
    vmovdqu ymm15, [rip + .Llimit]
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
    classify 0
    quartet rdi, 32
    vpand ymm3, ymm12, [rdi + 31]
    classify 0
    add rdi, 64

.Lpair64:
    quartet rdi, 0
    cmp rsi, 1856
    vpand ymm3, ymm12, [rdi - 1]
    classify 1
    // Once the first stream runs out of hints, issue two down the second.
    cmovb rdx, r10
    quartet rdi, 32
    prefetcht0 [r9]
    vpand ymm3, ymm12, [rdi + 31]
    classify 2

    quartet rcx, 0
    prefetcht0 [rdx]
    vpand ymm3, ymm12, [rcx - 1]
    classify 3
    quartet rcx, 32
    vpand ymm3, ymm12, [rcx + 31]
    classify 4
    ja .Lpair64

    // The final subtraction leaves no borrow.
    mov rdi, rcx
    mov edx, 1536
    mov esi, 3584
    jae .Lnext
.size accelerando_utf8_dual,.-accelerando_utf8_dual
.purgem quartet
.purgem classify
.popsection
