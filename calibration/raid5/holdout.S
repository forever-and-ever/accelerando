# A separate loop per quarter, 32 iterations each.
begin quarters
    xor eax,eax
    .irp limit,1024,2048,3072,4096
1:
        fold ymm0,0
        vmovdqa [rdi],ymm0
        add rax,32
        add rdi,32
        cmp rax,\limit
        jne 1b
    .endr
finish quarters

# O = A ^ B, then O ^= C and O ^= D.
begin threepass
    .irp src,rdx,rcx,r8
        xor eax,eax
        mov r9,rdi
1:
        .irp off,0,32
            .ifc \src,rdx
                vmovdqa ymm0,[rsi+rax+\off]
            .else
                vmovdqa ymm0,[r9+\off]
            .endif
            vpxor ymm0,ymm0,[\src+rax+\off]
            vmovdqa [r9+\off],ymm0
        .endr
        add r9,64
        add rax,64
        cmp rax,4096
        jne 1b
    .endr
finish threepass

# A scalar XOR tree split across two passes.
begin returnpass
    xor eax,eax
1:
    mov r9,[rsi+rax]
    xor r9,[rdx+rax]
    mov [rdi],r9
    add rdi,8
    add rax,8
    cmp rax,4096
    jne 1b
    sub rdi,4096
    xor eax,eax
1:
    mov r9,[rcx+rax]
    xor r9,[r8+rax]
    xor [rdi],r9
    add rdi,8
    add rax,8
    cmp rax,4096
    jne 1b
finish returnpass

# Descending two-update chains.
begin reverse64
    xor eax,eax
    add rax,4096
    add rdi,4096
1:
    sub rax,8
    sub rdi,8
    mov r9,[rsi+rax]
    xor r9,[rdx+rax]
    mov [rdi],r9
    .irp src,rcx,r8
        mov r9,[\src+rax]
        xor [rdi],r9
    .endr
    cmp rax,0
    jne 1b
finish reverse64

# Interleave 32-bit RMWs with an indexed destination.
begin duplex
    xor eax,eax
1:
    .irp src,rsi,rdx,rcx,r8
        .irp off,0,4
            mov r9d,[\src+rax+\off]
            .ifc \src,rsi
                mov [rdi+rax+\off],r9d
            .else
                xor [rdi+rax+\off],r9d
            .endif
        .endr
    .endr
    add rax,8
    cmp rax,4096
    jne 1b
finish duplex

# Start eight words side by side. Finish the two groups in reverse order.
begin skew
    xor eax,eax
1:
    .irp off,0,8,16,24,32,40,48,56
        mov r9,[rsi+rax+\off]
        mov [rdi+\off],r9
    .endr
    .irp group,32,0
        .irp src,rdx,rcx,r8
            .irp i,0,8,16,24
                mov r9,[\src+rax+\group+\i]
                xor [rdi+\group+\i],r9
            .endr
        .endr
    .endr
    add rdi,64
    add rax,64
    cmp rax,4096
    jne 1b
finish skew

# A vector first pair and a scalar second pair.
begin splice64
    xor eax,eax
1:
    vmovdqa ymm0,[rsi+rax]
    vpxor ymm0,ymm0,[rdx+rax]
    vmovdqa [rdi],ymm0
    .irp off,0,8,16,24
        mov r9,[rcx+rax+\off]
        xor r9,[r8+rax+\off]
        xor [rdi+\off],r9
    .endr
    add rdi,32
    add rax,32
    cmp rax,4096
    jne 1b
finish splice64

# Split each pair of 64-bit words at a different reduction depth.
begin uneven
    xor eax,eax
1:
    mov r9,[rsi+rax]
    mov [rdi],r9
    mov r9,[rsi+rax+8]
    xor r9,[rdx+rax+8]
    xor r9,[rcx+rax+8]
    mov [rdi+8],r9
    .irp src,rdx,rcx,r8
        mov r9,[\src+rax]
        xor [rdi],r9
    .endr
    mov r9,[r8+rax+8]
    xor [rdi+8],r9
    add rdi,16
    add rax,16
    cmp rax,4096
    jne 1b
finish uneven
