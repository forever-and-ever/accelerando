# Finish a partial XOR in memory with one, two or three RMWs.
.macro commit op, reg, index
    .if \index
        \op [rdi+rax+off],\reg
    .else
        \op [rdi+off],\reg
    .endif
.endm

.macro patch name, count, batches=1, index=0, reg=r9, size=8
begin \name
    xor eax,eax
1:
    .set off,0
    .rept \batches
        mov \reg,[rsi+rax+off]
        .set remaining,3
        .irp src,rdx,rcx,r8
            .if remaining>\count
                xor \reg,[\src+rax+off]
            .else
                .if remaining==\count
                    commit mov,\reg,\index
                .endif
                mov \reg,[\src+rax+off]
                commit xor,\reg,\index
            .endif
            .set remaining,remaining-1
        .endr
        .set off,off+\size
    .endr
    .if !\index
        add rdi,off
    .endif
    add rax,off
    cmp rax,4096
    jne 1b
finish \name
.endm

patch patch1,1
patch patch2,2
patch patch3x,3,1,1
patch patch14,1,4
patch patch24,2,4
patch patch34,3,4
patch patch34x,3,4,1

# Transpose the loop: update distinct destinations before returning to one.
.macro wave name, lanes
begin \name
    xor eax,eax
1:
    .irp src,rsi,rdx,rcx,r8
        .set off,0
        .rept \lanes
            mov r9,[\src+rax+off]
            .ifc \src,rsi
                mov [rdi+off],r9
            .else
                xor [rdi+off],r9
            .endif
            .set off,off+8
        .endr
    .endr
    add rdi,off
    add rax,off
    cmp rax,4096
    jne 1b
finish \name
.endm

wave wave4,4
wave wave16,16

wave wave2,2
wave wave8,8
patch patch12,1,2
patch patch22,2,2
patch patch32,3,2

# Carry one prefix through memory, RMW by RMW. Save the prior prefix
# in the current output word; cancel it there after each group.
begin serial
    xor eax,eax
1:
    mov r9,[rdi+4088]
    mov [rdi+rax],r9
    .irp src,rsi,rdx,rcx,r8
        mov r9,[\src+rax]
        xor [rdi+4088],r9
    .endr
    mov r9,[rdi+4088]
    xor [rdi+rax],r9
    add rax,8
    cmp rax,4088
    jne 1b
    mov r9,[rsi+rax]
    xor r9,[rdx+rax]
    xor r9,[rcx+rax]
    xor r9,[r8+rax]
    mov [rdi+rax],r9
finish serial
