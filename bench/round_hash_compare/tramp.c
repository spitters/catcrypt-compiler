/* tramp.c -- the wrappers of the compiler's objects and the callee-saved register check.
 *
 * The objects keep the System V callee-saved registers, so the symbols are called directly.
 * The wrappers load the message words, widen 32-bit words into 64-bit slots and narrow the
 * result on every call, inside the timed loop.  Compiled with the peers' flags.  The slot
 * arrays persist across calls, so output slots enter with zero high bits. */
#include <string.h>

#include "arms.h"

void ours_sha1_block(uint32_t h[5], const uint8_t blk[64]) {
  static uint64_t s[21], o[5];
  for (int i = 0; i < 5; i++) s[i] = h[i];
  for (int j = 0; j < 16; j++) {
    uint32_t w;
    memcpy(&w, blk + 4 * j, 4);
    s[5 + j] = __builtin_bswap32(w);
  }
  catcrypt_sha1_compress(o, s);
  for (int i = 0; i < 5; i++) h[i] = (uint32_t)o[i];
}

void ours_blake3_xof(const uint32_t cv[8], const uint8_t blk[64], uint8_t block_len,
                     uint64_t counter, uint8_t flags, uint8_t out[64]) {
  static uint64_t s[24], o[16];
  for (int i = 0; i < 8; i++) s[i] = cv[i];
  for (int j = 0; j < 16; j++) {
    uint32_t w;
    memcpy(&w, blk + 4 * j, 4);
    s[8 + j] = w;
  }
  catcrypt_blake3_compress(o, flags, block_len, counter >> 32, (uint32_t)counter, s);
  for (int i = 0; i < 16; i++) {
    uint32_t w = (uint32_t)o[i];
    memcpy(out + 4 * i, &w, 4);
  }
}

uint64_t ours_siphash24(const uint8_t key[16], const uint8_t *msg, size_t len) {
  uint64_t a[4], b[4], *s = a, *o = b, *t, k0, k1, m;
  memcpy(&k0, key, 8);
  memcpy(&k1, key + 8, 8);
  s[0] = k0 ^ 0x736f6d6570736575ULL;
  s[1] = k1 ^ 0x646f72616e646f6dULL;
  s[2] = k0 ^ 0x6c7967656e657261ULL;
  s[3] = k1 ^ 0x7465646279746573ULL;
  size_t n = len / 8;
  for (size_t i = 0; i < n; i++) {
    memcpy(&m, msg + 8 * i, 8);
    catcrypt_siphash_c2(o, m, s);
    t = s; s = o; o = t;
  }
  m = (uint64_t)len << 56;
  for (size_t i = 0; i < len % 8; i++) m |= (uint64_t)msg[8 * n + i] << (8 * i);
  catcrypt_siphash_c2(o, m, s);
  o[2] ^= 0xff;
  catcrypt_siphash_c4(s, 0, o);
  return s[0] ^ s[1] ^ s[2] ^ s[3];
}

/* %rdi = fn, %rsi..%r9 = a0..a4, a5 on the stack. */
__asm__(".text\n"
        ".globl abi_check_call\n"
        ".type abi_check_call,@function\n"
        ".p2align 4\n"
        "abi_check_call:\n"
        "  push %rbx\n  push %rbp\n  push %r12\n  push %r13\n  push %r14\n  push %r15\n"
        "  sub $8, %rsp\n"
        "  mov %rdi, %rax\n"
        "  mov %rsi, %rdi\n  mov %rdx, %rsi\n  mov %rcx, %rdx\n  mov %r8, %rcx\n"
        "  mov %r9, %r8\n  mov 64(%rsp), %r9\n"
        "  movabs $0x5a5a5a5a5a5a5a00, %rbx\n"
        "  lea 1(%rbx), %rbp\n  lea 2(%rbx), %r12\n  lea 3(%rbx), %r13\n"
        "  lea 4(%rbx), %r14\n  lea 5(%rbx), %r15\n"
        "  call *%rax\n"
        "  xor %eax, %eax\n"
        "  movabs $0x5a5a5a5a5a5a5a00, %rcx\n"
        "  xor %edx, %edx\n  cmp %rcx, %rbx\n  setne %dl\n  add %rdx, %rax\n"
        "  inc %rcx\n  xor %edx, %edx\n  cmp %rcx, %rbp\n  setne %dl\n  add %rdx, %rax\n"
        "  inc %rcx\n  xor %edx, %edx\n  cmp %rcx, %r12\n  setne %dl\n  add %rdx, %rax\n"
        "  inc %rcx\n  xor %edx, %edx\n  cmp %rcx, %r13\n  setne %dl\n  add %rdx, %rax\n"
        "  inc %rcx\n  xor %edx, %edx\n  cmp %rcx, %r14\n  setne %dl\n  add %rdx, %rax\n"
        "  inc %rcx\n  xor %edx, %edx\n  cmp %rcx, %r15\n  setne %dl\n  add %rdx, %rax\n"
        "  add $8, %rsp\n"
        "  pop %r15\n  pop %r14\n  pop %r13\n  pop %r12\n  pop %rbp\n  pop %rbx\n"
        "  ret\n"
        ".size abi_check_call, .-abi_check_call\n");
