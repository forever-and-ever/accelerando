.pushsection .text.accelerando_utf8,"ax",@progbits
.global accelerando_utf8_mosaic
.hidden accelerando_utf8_mosaic
.type accelerando_utf8_mosaic,@function
accelerando_utf8_mosaic:
.Lmosaic:
    // First window + one dense tile + room for either probe hit and the tail.
    cmp rsi, 704
    jb .Lraw
    xor eax, eax
    vpxor ymm0, ymm0, ymm0
    tables
    lea r8, [rdi + rsi - 64]
    front
    window 32
    vpand ymm3, ymm12, [rdi + 31]
    mix 0
    add rdi, 64
    lea rsi, [r8 - 640]

.Lpaint:
.irp d,0,32,64,96,128,160,192,224
    window \d
    vpand ymm3, ymm12, [rdi + \d - 1]
.if \d == 224
    // A scalar may cross into an otherwise ASCII group.
    vpor ymm1, ymm6, ymm6
.endif
    mix 0
.endr
    vptest ymm0, ymm0
    je .Lcontinue
    vzeroupper
    ret

.Lcontinue:
    cmp rsi, rdi
    jb .Lmend
.Lcoast:
    // RDI trails the frontier by 256. YMM1 also tests the preceding 32 signs.
    add rdi, 256
    vpor ymm1, ymm1, [rdi]
    vmovdqu ymm2, [rdi + 32]
    vpor ymm1, ymm1, [rdi + 64]
    vpor ymm2, ymm2, [rdi + 96]
    vpor ymm1, ymm1, ymm2
    vpmovmskb ecx, ymm1
    cmp rcx, 0
    ja .Lpaint
    vmovdqu ymm1, [rdi + 128]
    vmovdqu ymm2, [rdi + 160]
    vpor ymm1, ymm1, [rdi + 192]
    vpor ymm2, ymm2, [rdi + 224]
    vpor ymm1, ymm1, ymm2
    vpmovmskb ecx, ymm1
    cmp rcx, 0
    ja .Lnear
    cmp rsi, rdi
    jae .Lcoast
.Lmend:
    add rdi, 256
    lea rsi, [r8 + 64]
    sub rsi, rdi
    jae .Lnext
.Lnear:
    add rdi, 128
    jae .Lpaint
.size accelerando_utf8_mosaic,.-accelerando_utf8_mosaic
.purgem window
.purgem mix
.purgem tables
.purgem front
.purgem verdict
.popsection
