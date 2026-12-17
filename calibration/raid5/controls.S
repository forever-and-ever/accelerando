.intel_syntax noprefix
.text

.macro vector name, reg, size, count, indexed, method
.p2align 6
.global \name
.type \name,@function
\name:
    xor eax,eax
1:
    .set d,0
    .rept \count
    .ifc \method,chain
        vmovdqa \reg\()0,[rsi+rax+d]
        vpxor \reg\()0,\reg\()0,[rdx+rax+d]
        vpxor \reg\()0,\reg\()0,[rcx+rax+d]
        vpxor \reg\()0,\reg\()0,[r8+rax+d]
    .endif
    .ifc \method,tree
        vmovdqa \reg\()0,[rsi+rax+d]
        vmovdqa \reg\()1,[rdx+rax+d]
        vmovdqa \reg\()2,[rcx+rax+d]
        vmovdqa \reg\()3,[r8+rax+d]
        vpxor \reg\()0,\reg\()0,\reg\()1
        vpxor \reg\()2,\reg\()2,\reg\()3
        vpxor \reg\()0,\reg\()0,\reg\()2
    .endif
    .ifc \method,rolling
        # Recover this stripe as the difference between consecutive prefixes.
        vmovdqa \reg\()1,\reg\()2
        vpxor \reg\()2,\reg\()2,[rsi+rax+d]
        vpxor \reg\()2,\reg\()2,[rdx+rax+d]
        vpxor \reg\()2,\reg\()2,[rcx+rax+d]
        vpxor \reg\()2,\reg\()2,[r8+rax+d]
        vpxor \reg\()0,\reg\()1,\reg\()2
    .endif
    .if \indexed
        vmovdqa [rdi+rax+d],\reg\()0
    .else
        vmovdqa [rdi+d],\reg\()0
    .endif
    .set d,d+\size
    .endr
    .if !\indexed
        add rdi,d
    .endif
    add rax,d
    cmp rax,4096-(4096%d)
    jne 1b
    .set tail,0
    .rept (4096%d)/\size
        vmovdqa \reg\()0,[rsi+rax+tail]
        vpxor \reg\()0,\reg\()0,[rdx+rax+tail]
        vpxor \reg\()0,\reg\()0,[rcx+rax+tail]
        vpxor \reg\()0,\reg\()0,[r8+rax+tail]
        .if \indexed
            vmovdqa [rdi+rax+tail],\reg\()0
        .else
            vmovdqa [rdi+tail],\reg\()0
        .endif
        .set tail,tail+\size
    .endr
    vzeroupper
    ret
.size \name,.-\name
.endm

vector indexed,ymm,32,2,1,chain
vector odd,ymm,32,3,0,chain
vector narrow,xmm,16,5,0,chain
vector tree,ymm,32,4,0,tree
vector tree_index,xmm,16,4,1,tree
vector rolling,ymm,32,2,0,rolling

.macro scalar name, reg, size, indexed
.p2align 6
.global \name
.type \name,@function
\name:
    xor eax,eax
1:
    .set d,0
    .rept 4
        mov \reg,[rsi+rax+d]
        xor \reg,[rdx+rax+d]
        xor \reg,[rcx+rax+d]
        xor \reg,[r8+rax+d]
        .if \indexed
            mov [rdi+rax+d],\reg
        .else
            mov [rdi+d],\reg
        .endif
        .set d,d+\size
    .endr
    .if !\indexed
        add rdi,d
    .endif
    add rax,d
    cmp rax,4096
    jne 1b
    vzeroupper
    ret
.size \name,.-\name
.endm

scalar scalar64,r9,8,0
scalar scalar32,r9d,4,1

#include "audit.S"

#include "challenge.S"
#include "rmw.S"
#include "transfer.S"
#include "holdout.S"
.section .note.GNU-stack,"",@progbits
