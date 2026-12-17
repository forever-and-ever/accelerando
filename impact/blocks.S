.intel_syntax noprefix
.text
# One readable 4 KiB block in RDI. AL = 1 iff every byte is ASCII.
.macro scan name,head
.p2align 6
.global \name
.type \name, @function
\name:
    .if \head
    # Round up to the next sector. The first load covers the gap, the
    # last covers the suffix after 127 aligned loads. Repeated bytes
    # cannot change the OR. A 16-byte head requires p % 16 = 0.
    .if \head == 16
    vmovdqu xmm0, [rdi]
    .else
    vmovdqu ymm0, [rdi]
    .endif
    vpor ymm0, ymm0, [rdi + 4064]
    add rdi, 31
    and rdi, -32
    mov ecx, 15
    vmovdqa ymm1, [rdi]
    vmovdqa ymm2, [rdi + 32]
    vmovdqa ymm3, [rdi + 64]
    vpor ymm0, ymm0, [rdi + 96]
    vpor ymm1, ymm1, [rdi + 128]
    vpor ymm2, ymm2, [rdi + 160]
    vpor ymm3, ymm3, [rdi + 192]
    add rdi, 224
    .else
    mov ecx, 16
    vpxor xmm0, xmm0, xmm0
    vpxor xmm1, xmm1, xmm1
    vpxor xmm2, xmm2, xmm2
    vpxor xmm3, xmm3, xmm3
    .endif
.Lloop\@:
    vpor ymm0, ymm0, [rdi]
    vpor ymm1, ymm1, [rdi + 32]
    vpor ymm2, ymm2, [rdi + 64]
    vpor ymm3, ymm3, [rdi + 96]
    vpor ymm0, ymm0, [rdi + 128]
    vpor ymm1, ymm1, [rdi + 160]
    vpor ymm2, ymm2, [rdi + 192]
    vpor ymm3, ymm3, [rdi + 224]
    add rdi, 256
    sub ecx, 1
    jne .Lloop\@
    vpor ymm0, ymm0, ymm2
    vpor ymm1, ymm1, ymm3
    vpor ymm0, ymm0, ymm1
    vpmovmskb eax, ymm0
    test eax, eax
    sete al
.global \name\()_end
\name\()_end:
    vzeroupper
    ret
.size \name, .-\name
.endm
scan eight,0
scan fold16,16
scan fold32,32

.section .rodata
.p2align 5
.Ldigit: .ascii "0123456789abcdef0123456789abcdef"
.Lmul:   .rept 16
         .short 0x1001
         .endr
.text
# 4 KiB in RSI to 8 KiB in RDI; disjoint, aligned to 32 bytes.
.macro hex name, count, multiply
.p2align 6
.global \name
.type \name, @function
\name:
    vmovdqa ymm6, [rip + .Ldigit]
    .if \multiply
    vmovdqa ymm7, [rip + .Lmul]
    .endif
    mov ecx, 256 / \count
.Lloop\@:
    .set step, 0
    .rept \count
    vpmovzxbw ymm0, [rsi + 16*step]
    .if \multiply
    vpmullw ymm0, ymm0, ymm7
    .else
    vpsllw ymm1, ymm0, 12
    vpor ymm0, ymm0, ymm1
    .endif
    vpsrlw ymm0, ymm0, 4
    vpshufb ymm0, ymm6, ymm0
    vmovdqa [rdi + 32*step], ymm0
    .set step, step + 1
    .endr
    add rsi, (16*\count)
    add rdi, (32*\count)
    sub ecx, 1
    jne .Lloop\@
.global \name\()_end
\name\()_end:
    vzeroupper
    ret
.size \name, .-\name
.endm
hex mul4,4,1
hex mul8,8,1
hex shift8,8,0
.section .note.GNU-stack,"",@progbits
