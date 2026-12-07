/* chacha20_conf.c -- conformance of catcrypt_chacha20_block (gen/chacha20_block.o, the emit
 * row chacha20_block of linked-kernel-emit) at the u64-slot layout chachaKAbi: %rdi the 16
 * state slots, %rsi the 16 output slots, each slot a 64-bit word holding a 32-bit word with
 * zero high bits (also the entry values of the output slots).
 *
 * Checks:
 *   1. the block function vector of RFC 8439 2.3.2, computed by ours, HACL* and OpenSSL
 *      EVP_chacha20 over 64 zero bytes;
 *   2. NRAND random states (all 16 words) against HACL*'s block core;
 *   3. NRAND random key, counter and nonce words under the standard constants against
 *      OpenSSL;
 *   4. the high 32 bits of every output slot are zero, and the state slots are unchanged.
 * Usage: chacha20_conf [NRAND]; last line PASS or FAIL, exit code 1 on any mismatch. */
#include <openssl/evp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void catcrypt_chacha20_block(const uint64_t s[16], uint64_t o[16]);
void peer_hacl_chacha20_block(uint32_t out[16], const uint32_t st[16]);

static int bad = 0;

/* ours on 32-bit words through the u64 slots, with the slot checks */
static void ours_block(uint32_t out[16], const uint32_t st[16]) {
  uint64_t s[16], keep[16], o[16];
  for (int i = 0; i < 16; i++) s[i] = st[i];
  memcpy(keep, s, sizeof s);
  for (int i = 0; i < 16; i++) o[i] = 0xdeadbeefULL;
  catcrypt_chacha20_block(s, o);
  if (memcmp(keep, s, sizeof s)) { printf("INPUT-CHANGED\n"); bad = 1; }
  for (int i = 0; i < 16; i++) {
    if (o[i] >> 32) {
      printf("HIGH-BITS slot %d: %016llx\n", i, (unsigned long long)o[i]);
      bad = 1;
    }
    out[i] = (uint32_t)o[i];
  }
}

/* The block of a state with the standard constants through OpenSSL: 32-byte key (words
 * 4..11) and 16-byte IV (counter word 12, nonce words 13..15), 64 zero bytes. */
static int openssl_block(uint32_t out[16], const uint32_t st[16]) {
  uint8_t key[32], iv[16], zero[64] = {0}, ks[64];
  for (int i = 0; i < 32; i++) key[i] = (uint8_t)(st[4 + i / 4] >> (8 * (i % 4)));
  for (int i = 0; i < 16; i++) iv[i] = (uint8_t)(st[12 + i / 4] >> (8 * (i % 4)));
  EVP_CIPHER_CTX *c = EVP_CIPHER_CTX_new();
  int n = 0;
  int ok = c != NULL && EVP_EncryptInit_ex(c, EVP_chacha20(), NULL, key, iv) == 1 &&
           EVP_EncryptUpdate(c, ks, &n, zero, 64) == 1 && n == 64;
  EVP_CIPHER_CTX_free(c);
  if (!ok) return 0;
  for (int i = 0; i < 16; i++)
    out[i] = (uint32_t)ks[4 * i] | (uint32_t)ks[4 * i + 1] << 8 |
             (uint32_t)ks[4 * i + 2] << 16 | (uint32_t)ks[4 * i + 3] << 24;
  return 1;
}

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static uint64_t xs(void) {
  rng ^= rng >> 12;
  rng ^= rng << 25;
  rng ^= rng >> 27;
  return rng * 0x2545f4914f6cdd1dULL;
}

static void expect(const char *what, const uint32_t got[16], const uint32_t want[16]) {
  int ok = !memcmp(got, want, 16 * sizeof(uint32_t));
  printf("%s %s\n", ok ? "ok      " : "MISMATCH", what);
  if (!ok) bad = 1;
}

/* RFC 8439 2.3.2: the state (constants, key 00..1f, counter 1, nonce) and its block */
static const uint32_t RFC_STATE[16] = {
  0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u,
  0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
  0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu,
  0x00000001u, 0x09000000u, 0x4a000000u, 0x00000000u};
static const uint32_t RFC_BLOCK[16] = {
  0xe4e7f110u, 0x15593bd1u, 0x1fdd0f50u, 0xc47120a3u,
  0xc7f4d1c7u, 0x0368c033u, 0x9aaa2204u, 0x4e6cd4c3u,
  0x466482d2u, 0x09aa9f07u, 0x05d7c214u, 0xa2028bd9u,
  0xd19c12b5u, 0xb94e16deu, 0xe883d0cbu, 0x4e3c50a2u};

int main(int argc, char **argv) {
  int nrand = argc > 1 ? atoi(argv[1]) : 10000;
  uint32_t st[16], a[16], b[16];
  /* 1. RFC 8439 2.3.2 */
  ours_block(a, RFC_STATE);
  expect("ours: RFC 8439 2.3.2", a, RFC_BLOCK);
  peer_hacl_chacha20_block(a, RFC_STATE);
  expect("HACL*: RFC 8439 2.3.2", a, RFC_BLOCK);
  if (openssl_block(a, RFC_STATE)) expect("OpenSSL EVP_chacha20: RFC 8439 2.3.2", a, RFC_BLOCK);
  else { printf("OPENSSL-ERROR\n"); bad = 1; }
  /* 2. random states against HACL* */
  int nb1 = 0;
  for (int v = 0; v < nrand; v++) {
    for (int i = 0; i < 16; i++) st[i] = (uint32_t)xs();
    peer_hacl_chacha20_block(a, st);
    ours_block(b, st);
    if (memcmp(a, b, sizeof a)) { if (nb1 < 5) printf("HACL MISMATCH %d\n", v); nb1++; }
  }
  printf("random states vs HACL*: %d, %d mismatches\n", nrand, nb1);
  /* 3. random key, counter and nonce against OpenSSL */
  int nb2 = 0;
  for (int v = 0; v < nrand; v++) {
    memcpy(st, RFC_STATE, 4 * sizeof(uint32_t));
    for (int i = 4; i < 16; i++) st[i] = (uint32_t)xs();
    ours_block(b, st);
    if (!openssl_block(a, st) || memcmp(a, b, sizeof a)) {
      if (nb2 < 5) printf("OPENSSL MISMATCH %d\n", v);
      nb2++;
    }
  }
  printf("random states vs OpenSSL: %d, %d mismatches\n", nrand, nb2);
  if (nb1 || nb2) bad = 1;
  printf("%s\n", bad ? "FAIL" : "PASS");
  return bad;
}
