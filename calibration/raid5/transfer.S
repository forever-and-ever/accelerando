# Hold out 32-bit updates and an indexed pair of updates.
patch dword1,1,1,0,r9d,4
patch dword2,2,1,0,r9d,4
patch dword3,3,4,0,r9d,4
patch indexed2,2,2,1

# Visit four partial sums forwards, then backwards.
begin stagger
    xor eax,eax
1:
    .irp off,0,8,16,24
        mov r9,[rsi+rax+\off]
        xor r9,[rdx+rax+\off]
        mov [rdi+\off],r9
    .endr
    .irp off,24,16,8,0
        mov r9,[rcx+rax+\off]
        xor [rdi+\off],r9
        mov r9,[r8+rax+\off]
        xor [rdi+\off],r9
    .endr
    add rdi,32
    add rax,32
    cmp rax,4096
    jne 1b
finish stagger

# A wide initial store feeds four narrower chains.
begin veneer
    xor eax,eax
1:
    vmovdqa ymm0,[rsi+rax]
    vmovdqa [rdi],ymm0
    .irp off,0,8,16,24
        .irp src,rdx,rcx,r8
            mov r9,[\src+rax+\off]
            xor [rdi+\off],r9
        .endr
    .endr
    add rdi,32
    add rax,32
    cmp rax,4096
    jne 1b
finish veneer

# Add the last input a full page traversal later.
begin twice
    xor eax,eax
1:
    mov r9,[rsi+rax]
    xor r9,[rdx+rax]
    xor r9,[rcx+rax]
    mov [rdi+rax],r9
    add rax,8
    cmp rax,4096
    jne 1b
    xor eax,eax
1:
    mov r9,[r8+rax]
    xor [rdi+rax],r9
    add rax,8
    cmp rax,4096
    jne 1b
finish twice

# Interleave two groups half a page apart.
begin crossed
    xor eax,eax
1:
    .irp off,0,2048
        mov r9,[rsi+rax+\off]
        mov [rdi+\off],r9
    .endr
    .irp src,rdx,rcx,r8
        .irp off,2048,0
            mov r9,[\src+rax+\off]
            xor [rdi+\off],r9
        .endr
    .endr
    add rax,8
    add rdi,8
    cmp rax,2048
    jne 1b
finish crossed
