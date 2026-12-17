# An indexed store must advance over the untiled tail as well.
vector u3x,ymm,32,3,1,chain

.macro fold reg, off
    vmovdqa \reg,[rsi+rax+\off]
    .irp src,rdx,rcx,r8
        vpxor \reg,\reg,[\src+rax+\off]
    .endr
.endm

begin reverse
    xor eax,eax
    add rax,4096
    add rdi,4096
1:
    sub rax,64
    sub rdi,64
    fold ymm0,32
    vmovdqa [rdi+32],ymm0
    fold ymm1,0
    vmovdqa [rdi],ymm1
    cmp rax,0
    jne 1b
finish reverse

# Hold four partial results live; finish one source before the next.
begin staged
    xor eax,eax
1:
    .irp v,0,1,2,3
        vmovdqa ymm\v,[rsi+rax+32*\v]
    .endr
    .irp src,rdx,rcx,r8
        .irp v,0,1,2,3
            vpxor ymm\v,ymm\v,[\src+rax+32*\v]
        .endr
    .endr
    .irp v,0,1,2,3
        vmovdqa [rdi+32*\v],ymm\v
    .endr
    add rdi,128
    add rax,128
    cmp rax,4096
    jne 1b
finish staged

begin halves
    xor eax,eax
1:
    fold ymm0,0
    fold ymm1,2048
    vmovdqa [rdi+rax],ymm0
    vmovdqa [rdi+rax+2048],ymm1
    add rax,32
    cmp rax,2048
    jne 1b
finish halves

begin mixed
    xor eax,eax
1:
    fold ymm0,0
    fold xmm1,32
    fold xmm2,48
    vmovdqa [rdi],ymm0
    vmovdqa [rdi+32],xmm1
    vmovdqa [rdi+48],xmm2
    add rdi,64
    add rax,64
    cmp rax,4096
    jne 1b
finish mixed

begin hybrid
    xor eax,eax
1:
    fold ymm0,0
    fold xmm1,32
    vmovdqa [rdi],ymm0
    vmovdqa [rdi+32],xmm1
    .irp off,48,56
        mov r9,[rsi+rax+\off]
        .irp src,rdx,rcx,r8
            xor r9,[\src+rax+\off]
        .endr
        mov [rdi+\off],r9
    .endr
    add rdi,64
    add rax,64
    cmp rax,4096
    jne 1b
finish hybrid

# The first input of the next iteration arrives before this store.
begin pipeline
    xor eax,eax
    vmovdqa ymm0,[rsi+rax]
1:
    vpxor ymm1,ymm0,[rdx+rax]
    vmovdqa ymm0,[rsi+rax+32]
    vpxor ymm1,ymm1,[rcx+rax]
    vpxor ymm1,ymm1,[r8+rax]
    vmovdqa [rdi],ymm1
    add rdi,32
    add rax,32
    cmp rax,4064
    jne 1b
    vpxor ymm1,ymm0,[rdx+rax]
    vpxor ymm1,ymm1,[rcx+rax]
    vpxor ymm1,ymm1,[r8+rax]
    vmovdqa [rdi],ymm1
finish pipeline

begin patch64
    xor eax,eax
1:
    mov r9,[rsi+rax]
    mov [rdi],r9
    .irp src,rdx,rcx,r8
        mov r9,[\src+rax]
        xor [rdi],r9
    .endr
    add rdi,8
    add rax,8
    cmp rax,4096
    jne 1b
finish patch64
