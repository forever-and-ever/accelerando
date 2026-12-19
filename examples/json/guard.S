/* Arguments three and four arrive in RDX and RCX. */
.text
.globl check_short
.hidden check_short
.type check_short,@function
check_short:
#include "short.S"
    ret
.size check_short, .-check_short
.section .note.GNU-stack,"",@progbits
