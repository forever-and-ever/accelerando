vector u1,ymm,32,1,0,chain
vector u8,ymm,32,8,0,chain
vector odd7,ymm,32,7,0,chain
vector tree1,ymm,32,1,0,tree
vector tree2,ymm,32,2,0,tree
vector tree_x,xmm,16,4,0,tree
scalar scalar64x,r9,8,1
scalar scalar32n,r9d,4,0

.macro begin name
.p2align 6
.global \name
.type \name,@function
\name:
.endm

.macro finish name
    vzeroupper
    ret
.size \name,.-\name
.endm

# Half of the stores indexed.
begin half
    xor eax,eax
    mov r9,rdi
1:
    vmovdqa ymm0,[rsi+rax]
    vpxor ymm0,ymm0,[rdx+rax]
    vpxor ymm0,ymm0,[rcx+rax]
    vpxor ymm0,ymm0,[r8+rax]
    vmovdqa [rdi+rax],ymm0
    vmovdqa ymm1,[rsi+rax+32]
    vpxor ymm1,ymm1,[rdx+rax+32]
    vpxor ymm1,ymm1,[rcx+rax+32]
    vpxor ymm1,ymm1,[r8+rax+32]
    vmovdqa [r9+32],ymm1
    add r9,64
    add rax,64
    cmp rax,4096
    jne 1b
finish half

# (a^b)^(c^d) with folded loads.
begin pairtree
    xor eax,eax
1:
    .irp v,0,1
    vmovdqa ymm0,[rsi+rax+32*\v]
    vpxor ymm0,ymm0,[rdx+rax+32*\v]
    vmovdqa ymm1,[rcx+rax+32*\v]
    vpxor ymm1,ymm1,[r8+rax+32*\v]
    vpxor ymm0,ymm0,ymm1
    vmovdqa [rdi+32*\v],ymm0
    .endr
    add rdi,64
    add rax,64
    cmp rax,4096
    jne 1b
finish pairtree

# Register tree plus 2*copies register moves per vector; pad bytes of DS prefix per vector instruction.
.macro pad n
    .rept \n
    .byte 0x3e
    .endr
.endm
.macro treemov name, copies, fat
begin \name
    xor eax,eax
1:
    .irp v,0,1
    pad \fat
    vmovdqa ymm0,[rsi+rax+32*\v]
    pad \fat
    vmovdqa ymm1,[rdx+rax+32*\v]
    pad \fat
    vpxor ymm0,ymm0,ymm1
    pad \fat
    vmovdqa ymm1,[rcx+rax+32*\v]
    pad \fat
    vmovdqa ymm2,[r8+rax+32*\v]
    pad \fat
    vpxor ymm1,ymm1,ymm2
    pad \fat
    vpxor ymm0,ymm0,ymm1
    .rept \copies
    vmovdqa ymm3,ymm0
    vmovdqa ymm0,ymm3
    .endr
    pad \fat
    vmovdqa [rdi+32*\v],ymm0
    .endr
    add rdi,64
    add rax,64
    cmp rax,4096
    jne 1b
finish \name
.endm
treemov tm0,0,0
treemov tm1,1,0
treemov tm2,2,0
treemov fat,0,8

# Scalar, every pointer bumped, no unrolling.
begin bump64
    xor eax,eax
1:
    mov r9,[rsi]
    xor r9,[rdx]
    xor r9,[rcx]
    xor r9,[r8]
    mov [rdi],r9
    add rsi,8
    add rdx,8
    add rcx,8
    add r8,8
    add rdi,8
    add rax,8
    cmp rax,4096
    jne 1b
    sub rsi,4096
    sub rdx,4096
    sub rcx,4096
    sub r8,4096
finish bump64

# The reference loop, a byte at a time.
.macro bytes name, first
begin \name
    xor eax,eax
1:
    \first [rsi+rax]
    xor r9b,[rdx+rax]
    xor r9b,[rcx+rax]
    xor r9b,[r8+rax]
    mov [rdi+rax],r9b
    add rax,1
    cmp rax,4096
    jne 1b
finish \name
.endm
bytes octet, "movzx r9d,byte ptr"
bytes octet_merge, "mov r9b,"

# Two passes: O = A^B, then O ^= C^D.
begin passes2
    xor eax,eax
    mov r9,rdi
1:
    vmovdqa ymm0,[rsi+rax]
    vmovdqa ymm1,[rsi+rax+32]
    vpxor ymm0,ymm0,[rdx+rax]
    vpxor ymm1,ymm1,[rdx+rax+32]
    vmovdqa [r9],ymm0
    vmovdqa [r9+32],ymm1
    add r9,64
    add rax,64
    cmp rax,4096
    jne 1b
    xor eax,eax
    mov r9,rdi
1:
    vmovdqa ymm0,[r9]
    vmovdqa ymm1,[r9+32]
    vpxor ymm0,ymm0,[rcx+rax]
    vpxor ymm1,ymm1,[rcx+rax+32]
    vpxor ymm0,ymm0,[r8+rax]
    vpxor ymm1,ymm1,[r8+rax+32]
    vmovdqa [r9],ymm0
    vmovdqa [r9+32],ymm1
    add r9,64
    add rax,64
    cmp rax,4096
    jne 1b
finish passes2

# Four passes: O = A, then O ^= B, C, D in turn.
begin passes4
    xor eax,eax
    mov r9,rdi
1:
    vmovdqa ymm0,[rsi+rax]
    vmovdqa ymm1,[rsi+rax+32]
    vmovdqa [r9],ymm0
    vmovdqa [r9+32],ymm1
    add r9,64
    add rax,64
    cmp rax,4096
    jne 1b
    .irp src,rdx,rcx,r8
    xor eax,eax
    mov r9,rdi
1:
    vmovdqa ymm0,[r9]
    vmovdqa ymm1,[r9+32]
    vpxor ymm0,ymm0,[\src+rax]
    vpxor ymm1,ymm1,[\src+rax+32]
    vmovdqa [r9],ymm0
    vmovdqa [r9+32],ymm1
    add r9,64
    add rax,64
    cmp rax,4096
    jne 1b
    .endr
finish passes4

# Accumulate each vector through its output slot.
begin memacc
    xor eax,eax
1:
    vmovdqa ymm0,[rsi+rax]
    vmovdqa [rdi],ymm0
    .irp src,rdx,rcx,r8
    vmovdqa ymm0,[\src+rax]
    vpxor ymm0,ymm0,[rdi]
    vmovdqa [rdi],ymm0
    .endr
    add rdi,32
    add rax,32
    cmp rax,4096
    jne 1b
finish memacc

# Rolling prefix carried through the last output vector.
begin memroll
    xor eax,eax
    lea r9,[rdi+4064]
1:
    vmovdqa ymm1,[r9]
    vpxor ymm2,ymm1,[rsi+rax]
    vpxor ymm2,ymm2,[rdx+rax]
    vpxor ymm2,ymm2,[rcx+rax]
    vpxor ymm2,ymm2,[r8+rax]
    vmovdqa [r9],ymm2
    vpxor ymm0,ymm1,ymm2
    vmovdqa [rdi],ymm0
    add rdi,32
    add rax,32
    cmp rax,4064
    jne 1b
    vmovdqa ymm0,[rsi+rax]
    vpxor ymm0,ymm0,[rdx+rax]
    vpxor ymm0,ymm0,[rcx+rax]
    vpxor ymm0,ymm0,[r8+rax]
    vmovdqa [rdi],ymm0
finish memroll

# The same in one general register, prefix in the last output quadword.
begin memroll64
    xor eax,eax
1:
    mov r9,[rdi+4088]
    mov [rdi+rax],r9
    xor r9,[rsi+rax]
    xor r9,[rdx+rax]
    xor r9,[rcx+rax]
    xor r9,[r8+rax]
    mov [rdi+4088],r9
    xor [rdi+rax],r9
    add rax,8
    cmp rax,4088
    jne 1b
    mov r9,[rsi+rax]
    xor r9,[rdx+rax]
    xor r9,[rcx+rax]
    xor r9,[r8+rax]
    mov [rdi+rax],r9
finish memroll64

# Rolling prefix restarted every k vectors.
.macro restart name, k, reg=ymm, size=32
begin \name
    xor eax,eax
1:
    vmovdqa \reg\()2,[rsi+rax]
    vpxor \reg\()2,\reg\()2,[rdx+rax]
    vpxor \reg\()2,\reg\()2,[rcx+rax]
    vpxor \reg\()2,\reg\()2,[r8+rax]
    vmovdqa [rdi],\reg\()2
    .set d,\size
    .rept \k-1
    vmovdqa \reg\()1,\reg\()2
    vpxor \reg\()2,\reg\()2,[rsi+rax+d]
    vpxor \reg\()2,\reg\()2,[rdx+rax+d]
    vpxor \reg\()2,\reg\()2,[rcx+rax+d]
    vpxor \reg\()2,\reg\()2,[r8+rax+d]
    vpxor \reg\()0,\reg\()1,\reg\()2
    vmovdqa [rdi+d],\reg\()0
    .set d,d+\size
    .endr
    add rdi,d
    add rax,d
    cmp rax,4096
    jne 1b
finish \name
.endm
restart restart4,4
restart restart8,8
restart restart16,16

# Legacy SSE in one register; dirty leaves the upper half of YMM0 nonzero on entry.
.macro ssechain name, dirty
begin \name
    .if \dirty
    vpcmpeqd ymm0,ymm0,ymm0
    .endif
.global \name\()_lo
\name\()_lo:
    xor eax,eax
1:
    .irp o,0,16
    movdqa xmm0,[rsi+rax+\o]
    pxor xmm0,[rdx+rax+\o]
    pxor xmm0,[rcx+rax+\o]
    pxor xmm0,[r8+rax+\o]
    movdqa [rdi+\o],xmm0
    .endr
    add rdi,32
    add rax,32
    cmp rax,4096
    jne 1b
finish \name
.endm
ssechain sse,0
ssechain sse_dirty,1

vector u1x,ymm,32,1,1,chain

# Scalar quadwords, one per iteration: n input pointers bumped, s increments split in two.
.macro inc reg, split
    .if \split
    add \reg,4
    add \reg,4
    .else
    add \reg,8
    .endif
.endm
.macro bumped name, n, s
begin \name
    xor eax,eax
1:
    .if \n>=1
    mov r9,[rsi]
    .else
    mov r9,[rsi+rax]
    .endif
    .if \n>=2
    xor r9,[rdx]
    .else
    xor r9,[rdx+rax]
    .endif
    .if \n>=3
    xor r9,[rcx]
    .else
    xor r9,[rcx+rax]
    .endif
    .if \n>=4
    xor r9,[r8]
    .else
    xor r9,[r8+rax]
    .endif
    mov [rdi],r9
    .if \n>=1
    inc rsi,(\s>=3)
    .endif
    .if \n>=2
    inc rdx,(\s>=4)
    .endif
    .if \n>=3
    inc rcx,(\s>=5)
    .endif
    .if \n>=4
    inc r8,(\s>=6)
    .endif
    inc rdi,(\s>=2)
    inc rax,(\s>=1)
    cmp rax,4096
    jne 1b
    .if \n>=1
    sub rsi,4096
    .endif
    .if \n>=2
    sub rdx,4096
    .endif
    .if \n>=3
    sub rcx,4096
    .endif
    .if \n>=4
    sub r8,4096
    .endif
finish \name
.endm
bumped b2,0,0
bumped b3,1,0
bumped b4,2,0
bumped b5,3,0
bumped b8,4,2
bumped b10,4,4
bumped b12,4,6

# tm0 plus dead integer work per iteration.
.macro treeint name, extra
begin \name
    xor eax,eax
1:
    .irp v,0,1
    vmovdqa ymm0,[rsi+rax+32*\v]
    vmovdqa ymm1,[rdx+rax+32*\v]
    vpxor ymm0,ymm0,ymm1
    vmovdqa ymm1,[rcx+rax+32*\v]
    vmovdqa ymm2,[r8+rax+32*\v]
    vpxor ymm1,ymm1,ymm2
    vpxor ymm0,ymm0,ymm1
    vmovdqa [rdi+32*\v],ymm0
    .endr
    .rept \extra
    lea r9,[rax+1]
    .endr
    add rdi,64
    add rax,64
    cmp rax,4096
    jne 1b
finish \name
.endm
treeint tmi2,2
treeint tmi4,4

restart restart2,2
restart restart32,32
restart restart64,64

# The certified loop plus n eliminated register moves per iteration.
.macro renames name, n
begin \name
    xor eax,eax
1:
    .irp v,0,1
    vmovdqa ymm\v,[rsi+rax+32*\v]
    vpxor ymm\v,ymm\v,[rdx+rax+32*\v]
    vpxor ymm\v,ymm\v,[rcx+rax+32*\v]
    vpxor ymm\v,ymm\v,[r8+rax+32*\v]
    vmovdqa [rdi+32*\v],ymm\v
    .endr
    .rept \n
    mov r9,rax
    .endr
    add rdi,64
    add rax,64
    cmp rax,4096
    jne 1b
finish \name
.endm
renames rn6,6
renames rn12,12
renames rn18,18

vector tree3,ymm,32,3,0,tree
vector tree1x,xmm,16,1,0,tree
vector roll_x,xmm,16,2,0,rolling
vector u4x,ymm,32,4,1,chain
vector narrow1,xmm,16,1,0,chain
bumped b7,4,1
bumped b9,4,3
treemov tm3,3,0
treeint tmi6,6
renames rn9,9
renames rn24,24
restart restartx8,8,xmm,16
restart restartx16,16,xmm,16
