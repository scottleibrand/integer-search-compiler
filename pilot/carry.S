/* System V AMD64. No memory writes. Return the lifted sum in RDX:RAX. */
.text
.globl isc_carry
.type isc_carry,@function
isc_carry:
    xor %eax,%eax
    xor %edx,%edx
    test %rsi,%rsi
    je .Ldone
.Lloop:
    mov (%rdi),%rcx
    cmp %rax,%rcx
    adc $0,%rdx
    mov %rcx,%rax
    add $8,%rdi
    dec %rsi
    jne .Lloop
.Ldone:
    ret
.size isc_carry,.-isc_carry
.section .note.GNU-stack,"",@progbits
