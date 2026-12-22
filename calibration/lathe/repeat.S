// seq(function, source0, source1, count, destination, even calls)
// Preserve the two pointers in nonvolatiles. Ten caller instructions
// per two calls include both CALLs, SUB, and JNZ.
.text
.globl seq
.type seq,@function
.p2align 6
seq:
    push %rbx
    push %rbp
    push %r12
    push %r13
    push %r14
    push %r15
    sub $8,%rsp
    mov %rdi,%rbp
    mov %rsi,%r12
    mov %rdx,%r13
    mov %rcx,%r14
    mov %r8,%r15
    mov %r9,%rbx
.p2align 4
1:
    mov %r12,%rdi
    mov %r14,%rsi
    mov %r15,%rdx
    call *%rbp
    mov %r13,%rdi
    mov %r14,%rsi
    mov %r15,%rdx
    call *%rbp
    sub $2,%rbx
    jnz 1b
    mfence
    add $8,%rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbp
    pop %rbx
    ret
.size seq,.-seq
.section .note.GNU-stack,"",@progbits
