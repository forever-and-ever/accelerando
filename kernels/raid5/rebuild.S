.intel_syntax noprefix
.text
.p2align 6
.global rebuild
.type rebuild, @function
rebuild:
    xor eax, eax
.Lline:
    .irp v,0,1
    vmovdqa ymm\v, [rsi + rax + 32*\v]
    vpxor   ymm\v, ymm\v, [rdx + rax + 32*\v]
    vpxor   ymm\v, ymm\v, [rcx + rax + 32*\v]
    vpxor   ymm\v, ymm\v, [r8  + rax + 32*\v]
    vmovdqa [rdi + 32*\v], ymm\v
    .endr
    add rdi, 64
    add rax, 64
    cmp rax, 4096
    jne .Lline
.global rebuild_end
.hidden rebuild_end
rebuild_end:
    vzeroupper
    ret
.size rebuild, .-rebuild
.section .note.GNU-stack,"",@progbits
