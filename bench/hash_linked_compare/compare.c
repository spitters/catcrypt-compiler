/* compare.c -- conformance and timing of the compiler's SHA-512, SHA-256, BLAKE2b,
 * Keccak-f[1600] and ChaCha20 block objects against OpenSSL, HACL* and XKCP.
 *
 *   compare conform [NRAND]   official vectors, then NRAND random inputs per
 *                             kernel compared word for word with every peer;
 *                             exit 1 on any mismatch.
 *   compare bench [--cpu C] [--samples S] [--inner I] [--run R] [--label L]
 *                             TSV: kernel, arm, median and minimum TSC cycles
 *                             per call over S samples of I chained calls; for the
 *                             4-lane rows (kernel *_x4), cycles per call / 4.
 *
 * Chaining: every arm's call depends on the previous call's output, so no arm
 * overlaps independent calls.  The peers update their state in place; ours
 * alternates two input arrays, writing each call's output words into the
 * chaining words (or lanes) of the other array.  The SHA-512, SHA-256 and BLAKE2b
 * arms all take the message block: ours through the block wrappers of tramp.c,
 * which load the message words on every call.  The SHA-256 and ChaCha20 wrappers
 * take 32-bit words and widen and narrow the u64 slots on every call.  The
 * ChaCha20 block arms chain the whole 16-word state: each call's block is the next
 * call's state.  The OpenSSL
 * ChaCha20 arm (openssl_evp_stream) is the stream cipher on 64 bytes of one
 * running context, which is not the same work as one block call.  Ours is called
 * directly: the objects keep the System V callee-saved registers, which the
 * conformance run checks (abi_check_call).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "affinity.h"
#include "arms.h"
#include "tscbench.h"

/* ---- inputs ---------------------------------------------------------------- */

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd64(void) {
  uint64_t x = rng_state;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  rng_state = x;
  return x * 0x2545F4914F6CDD1DULL;
}
static void rnd_bytes(uint8_t *p, int n) {
  for (int i = 0; i < n; i++) p[i] = (uint8_t)rnd64();
}

static uint64_t load_le64(const uint8_t *p) {
  uint64_t w = 0;
  for (int i = 7; i >= 0; i--) w = (w << 8) | p[i];
  return w;
}
static void store_be64(uint8_t *p, uint64_t w) {
  for (int i = 7; i >= 0; i--) { p[i] = (uint8_t)w; w >>= 8; }
}
static void store_le64(uint8_t *p, uint64_t w) {
  for (int i = 0; i < 8; i++) { p[i] = (uint8_t)w; w >>= 8; }
}

static const uint64_t SHA512_IV[8] = {
  0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL, 0x3c6ef372fe94f82bULL,
  0xa54ff53a5f1d36f1ULL, 0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
  0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL};

static const uint32_t SHA256_IV[8] = {
  0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
  0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};

/* RFC 8439 2.3.2: the state (constants, key 00..1f, counter 1, nonce) and its block. */
static const uint32_t CHACHA_RFC_STATE[16] = {
  0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u,
  0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
  0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu,
  0x00000001u, 0x09000000u, 0x4a000000u, 0x00000000u};
static const uint32_t CHACHA_RFC_BLOCK[16] = {
  0xe4e7f110u, 0x15593bd1u, 0x1fdd0f50u, 0xc47120a3u,
  0xc7f4d1c7u, 0x0368c033u, 0x9aaa2204u, 0x4e6cd4c3u,
  0x466482d2u, 0x09aa9f07u, 0x05d7c214u, 0xa2028bd9u,
  0xd19c12b5u, 0xb94e16deu, 0xe883d0cbu, 0x4e3c50a2u};

/* ---- the three kernels as functions of (state, block) ------------------------ */

/* Ours through the block wrappers that the timing calls. */
static void ours_sha512(uint64_t h[8], const uint8_t blk[128]) {
  uint64_t src[24], dst[8];
  memcpy(src, h, 8 * sizeof(uint64_t));
  ours_sha512_block(dst, src, blk);
  memcpy(h, dst, sizeof dst);
}

static void ours_blake2b(uint64_t h[8], const uint8_t blk[128], uint64_t t0, uint64_t t1,
                         int last) {
  uint64_t src[24], dst[8];
  memcpy(src, h, 8 * sizeof(uint64_t));
  ours_blake2b_block(dst, src, blk, t0, t1, last ? ~0ULL : 0ULL);
  memcpy(h, dst, sizeof dst);
}

static void hacl_blake2b(uint64_t h[8], const uint8_t blk[128], uint64_t t0, uint64_t t1,
                         int last) {
  uint64_t hash16[16], wv[16];
  peer_hacl_blake2b_init_rows(hash16, h);
  peer_hacl_blake2b(hash16, wv, blk, t0, t1, last);
  memcpy(h, hash16, 8 * sizeof(uint64_t));
}

static void hacl_blake2b_simd256(uint64_t h[8], const uint8_t blk[128], uint64_t t0,
                                 uint64_t t1, int last) {
  _Alignas(32) uint64_t hash16[16];
  _Alignas(32) uint64_t wv[16];
  peer_hacl_blake2b_init_rows(hash16, h);
  peer_hacl_blake2b_simd256(hash16, wv, blk, t0, t1, last);
  memcpy(h, hash16, 8 * sizeof(uint64_t));
}

/* 4-lane states: word i of lane j at st[4i + j]. */
static void x4_set(uint64_t *st, int words, int j, const uint64_t *w) {
  for (int i = 0; i < words; i++) st[4 * i + j] = w[i];
}
static void x4_get(const uint64_t *st, int words, int j, uint64_t *w) {
  for (int i = 0; i < words; i++) w[i] = st[4 * i + j];
}

static void ours_keccak(uint64_t s[25]) {
  uint64_t out[25];
  catcrypt_keccak_f1600(out, s);
  memcpy(s, out, sizeof out);
}

/* ---- conformance --------------------------------------------------------- */

static int failures = 0;

/* The u64 slots of a narrow-width kernel's output: high halves zero, low halves
 * returned. */
static void narrow_slots(const char *what, uint32_t *out, const uint64_t *slots, int n) {
  for (int i = 0; i < n; i++) {
    if (slots[i] >> 32) {
      printf("MISMATCH %s slot %d has high bits: %016llx\n", what, i,
             (unsigned long long)slots[i]);
      failures++;
    }
    out[i] = (uint32_t)slots[i];
  }
}

/* Ours: the wrapper that the timing calls, and a direct call of the kernel with the
 * checks that the input slots are unchanged and the output high halves are zero.
 * Both results must agree; the wrapper's is returned. */
static void ours_sha256(uint32_t h[8], const uint8_t blk[64]) {
  uint64_t src[24], keep[24], dst[8] = {0};
  uint32_t direct[8];
  for (int i = 0; i < 8; i++) src[i] = h[i];
  for (int j = 0; j < 16; j++)
    src[8 + j] = (uint32_t)blk[4 * j] << 24 | (uint32_t)blk[4 * j + 1] << 16 |
                 (uint32_t)blk[4 * j + 2] << 8 | (uint32_t)blk[4 * j + 3];
  memcpy(keep, src, sizeof src);
  catcrypt_sha256_compress(dst, src);
  if (memcmp(keep, src, sizeof src)) {
    printf("MISMATCH sha256 ours changed its input slots\n");
    failures++;
  }
  narrow_slots("sha256 ours", direct, dst, 8);
  ours_sha256_block(h, blk);
  if (memcmp(h, direct, sizeof direct)) {
    printf("MISMATCH sha256 ours: wrapper vs direct call\n");
    failures++;
  }
}

static void ours_chacha20(uint32_t out[16], const uint32_t st[16]) {
  uint64_t s[16], keep[16], o[16] = {0};
  uint32_t direct[16];
  for (int i = 0; i < 16; i++) s[i] = st[i];
  memcpy(keep, s, sizeof s);
  catcrypt_chacha20_block(s, o);
  if (memcmp(keep, s, sizeof s)) {
    printf("MISMATCH chacha20 ours changed its state slots\n");
    failures++;
  }
  narrow_slots("chacha20 ours", direct, o, 16);
  ours_chacha20_block(out, st);
  if (memcmp(out, direct, sizeof direct)) {
    printf("MISMATCH chacha20 ours: wrapper vs direct call\n");
    failures++;
  }
}

/* OpenSSL's block, for states under the standard constants. */
static void openssl_chacha20(uint32_t out[16], const uint32_t st[16]) {
  if (!peer_openssl_chacha20_block(out, st)) {
    printf("MISMATCH OpenSSL EVP_chacha20 error\n");
    failures++;
    memset(out, 0, 16 * sizeof(uint32_t));
  }
}

static void check_words(const char *what, const uint64_t *a, const uint64_t *b, int n) {
  for (int i = 0; i < n; i++)
    if (a[i] != b[i]) {
      printf("MISMATCH %s word %d: %016llx != %016llx\n", what, i, (unsigned long long)a[i],
             (unsigned long long)b[i]);
      failures++;
      return;
    }
}

static void check_bytes(const char *what, const uint8_t *a, const uint8_t *b, int n) {
  if (memcmp(a, b, (size_t)n) != 0) {
    printf("MISMATCH %s\n", what);
    failures++;
  } else {
    printf("ok       %s\n", what);
  }
}

static void hex_to_bytes(const char *hex, uint8_t *out, int n) {
  for (int i = 0; i < n; i++) {
    unsigned v;
    sscanf(hex + 2 * i, "%2x", &v);
    out[i] = (uint8_t)v;
  }
}

/* The 4-lane arms on one input: the input in all four lanes, the lanes checked
 * equal, lane 0 returned. */
static void hacl_sha512_x4_all(uint64_t h[8], const uint8_t blk[128]) {
  _Alignas(32) uint64_t st[32];
  uint64_t w[8];
  for (int j = 0; j < 4; j++) x4_set(st, 8, j, h);
  peer_hacl_sha512_x4(st, blk, blk, blk, blk);
  x4_get(st, 8, 0, h);
  for (int j = 1; j < 4; j++) {
    x4_get(st, 8, j, w);
    check_words("sha512 hacl_vec256_x4 lane j vs lane 0", w, h, 8);
  }
}

static void hacl_keccak_x4_all(uint64_t s[25]) {
  _Alignas(32) uint64_t st[100];
  uint64_t w[25];
  for (int j = 0; j < 4; j++) x4_set(st, 25, j, s);
  peer_hacl_keccak_x4_absorb0(st);
  x4_get(st, 25, 0, s);
  for (int j = 1; j < 4; j++) {
    x4_get(st, 25, j, w);
    check_words("keccak hacl_simd256_x4 state j vs state 0", w, s, 25);
  }
}

typedef void (*sha256_fn)(uint32_t h[8], const uint8_t blk[64]);
typedef void (*chacha20_fn)(uint32_t out[16], const uint32_t st[16]);
typedef void (*sha512_fn)(uint64_t h[8], const uint8_t blk[128]);
typedef void (*blake2b_fn)(uint64_t h[8], const uint8_t blk[128], uint64_t t0, uint64_t t1,
                           int last);
typedef void (*keccak_fn)(uint64_t s[25]);

static const struct { const char *arm; sha512_fn f; } SHA512_ARMS[] = {
    {"ours", ours_sha512},
    {"openssl", peer_openssl_sha512},
    {"hacl", peer_hacl_sha512},
    {"hacl_vec256_x4", hacl_sha512_x4_all}};
static const struct { const char *arm; blake2b_fn f; } BLAKE2B_ARMS[] = {
    {"ours", ours_blake2b},
    {"hacl", hacl_blake2b},
    {"hacl_simd256", hacl_blake2b_simd256}};
static const struct { const char *arm; keccak_fn f; } KECCAK_ARMS[] = {
    {"ours", ours_keccak},
    {"xkcp", peer_xkcp_keccak_f1600},
    {"xkcp_avx2", peer_xkcp_avx2_keccak_f1600},
    {"xkcp_avx512", peer_xkcp_avx512_keccak_f1600},
    {"hacl", peer_hacl_keccak_f1600},
    {"hacl_simd256_x4", hacl_keccak_x4_all}};
static const struct { const char *arm; sha256_fn f; } SHA256_ARMS[] = {
    {"ours", ours_sha256},
    {"openssl", peer_openssl_sha256},
    {"hacl", peer_hacl_sha256}};
static const struct { const char *arm; chacha20_fn f; } CHACHA20_ARMS[] = {
    {"ours", ours_chacha20},
    {"hacl", peer_hacl_chacha20_block},
    {"openssl_evp_stream", openssl_chacha20}};
#define NARMS(a) ((int)(sizeof(a) / sizeof((a)[0])))

/* FIPS 180-4 / FIPS 202 / RFC 7693 vectors for the message "abc". */
static const char *SHA512_ABC =
    "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
    "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f";
static const char *BLAKE2B512_ABC =
    "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1"
    "7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923";
static const char *SHA3_256_ABC =
    "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532";
static const char *SHA256_ABC =
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

/* Every arm, ours and each peer, computes each vector on its own. */
static void vectors(void) {
  const uint8_t abc[3] = {'a', 'b', 'c'};
  uint8_t want[64], evp[64];
  unsigned evplen = 0;
  char what[160];

  /* SHA-512("abc"): one compression from the IV over the padded block. */
  {
    uint8_t blk[128] = {0}, got[64];
    memcpy(blk, abc, 3);
    blk[3] = 0x80;
    blk[127] = 24;
    hex_to_bytes(SHA512_ABC, want, 64);
    if (evp_digest("SHA512", abc, 3, evp, &evplen)) check_bytes("vector literal SHA-512(abc) = OpenSSL EVP", want, evp, 64);
    for (int a = 0; a < NARMS(SHA512_ARMS); a++) {
      uint64_t h[8];
      memcpy(h, SHA512_IV, sizeof h);
      SHA512_ARMS[a].f(h, blk);
      for (int i = 0; i < 8; i++) store_be64(got + 8 * i, h[i]);
      snprintf(what, sizeof what, "%s sha512_compress: SHA-512(abc) (FIPS 180-4)", SHA512_ARMS[a].arm);
      check_bytes(what, got, want, 64);
    }
  }

  /* SHA-256("abc"): one compression from the IV over the padded block. */
  {
    uint8_t blk[64] = {0}, got[32];
    memcpy(blk, abc, 3);
    blk[3] = 0x80;
    blk[63] = 24;
    hex_to_bytes(SHA256_ABC, want, 32);
    if (evp_digest("SHA256", abc, 3, evp, &evplen)) check_bytes("vector literal SHA-256(abc) = OpenSSL EVP", want, evp, 32);
    for (int a = 0; a < NARMS(SHA256_ARMS); a++) {
      uint32_t h[8];
      memcpy(h, SHA256_IV, sizeof h);
      SHA256_ARMS[a].f(h, blk);
      for (int i = 0; i < 32; i++) got[i] = (uint8_t)(h[i / 4] >> (24 - 8 * (i % 4)));
      snprintf(what, sizeof what, "%s sha256_compress: SHA-256(abc) (FIPS 180-4)", SHA256_ARMS[a].arm);
      check_bytes(what, got, want, 32);
    }
  }

  /* ChaCha20 block of the RFC 8439 2.3.2 state; the OpenSSL arm computes it too. */
  for (int a = 0; a < NARMS(CHACHA20_ARMS); a++) {
    uint32_t out[16];
    CHACHA20_ARMS[a].f(out, CHACHA_RFC_STATE);
    snprintf(what, sizeof what, "%s chacha20_block: RFC 8439 2.3.2", CHACHA20_ARMS[a].arm);
    check_bytes(what, (const uint8_t *)out, (const uint8_t *)CHACHA_RFC_BLOCK, 64);
  }

  /* BLAKE2b-512("abc"): h = IV ^ P (digest 64, no key), t = 3, final flag. */
  {
    uint8_t blk[128] = {0}, got[64];
    memcpy(blk, abc, 3);
    hex_to_bytes(BLAKE2B512_ABC, want, 64);
    if (evp_digest("BLAKE2B-512", abc, 3, evp, &evplen)) check_bytes("vector literal BLAKE2b-512(abc) = OpenSSL EVP", want, evp, 64);
    for (int a = 0; a < NARMS(BLAKE2B_ARMS); a++) {
      uint64_t h[8];
      memcpy(h, SHA512_IV, sizeof h);
      h[0] ^= 0x01010040ULL;
      BLAKE2B_ARMS[a].f(h, blk, 3, 0, 1);
      for (int i = 0; i < 8; i++) store_le64(got + 8 * i, h[i]);
      snprintf(what, sizeof what, "%s blake2b_compress: BLAKE2b-512(abc) (RFC 7693 App. A)", BLAKE2B_ARMS[a].arm);
      check_bytes(what, got, want, 64);
    }
    /* The Rust peers expose whole digests only. */
    rc_blake2b512(abc, 3, got);
    check_bytes("rustcrypto blake2b512: BLAKE2b-512(abc) (RFC 7693 App. A)", got, want, 64);
    lc_blake2b512(abc, 3, got);
    check_bytes("libcrux blake2b512: BLAKE2b-512(abc) (RFC 7693 App. A)", got, want, 64);
  }

  /* SHA3-256("abc"): one permutation of the absorbed padded block (rate 136). */
  {
    uint8_t blk[200] = {0}, got[32];
    memcpy(blk, abc, 3);
    blk[3] ^= 0x06;
    blk[135] ^= 0x80;
    hex_to_bytes(SHA3_256_ABC, want, 32);
    if (evp_digest("SHA3-256", abc, 3, evp, &evplen)) check_bytes("vector literal SHA3-256(abc) = OpenSSL EVP", want, evp, 32);
    for (int a = 0; a < NARMS(KECCAK_ARMS); a++) {
      uint64_t s[25];
      for (int i = 0; i < 25; i++) s[i] = load_le64(blk + 8 * i);
      KECCAK_ARMS[a].f(s);
      for (int i = 0; i < 4; i++) store_le64(got + 8 * i, s[i]);
      snprintf(what, sizeof what, "%s keccak_f1600: SHA3-256(abc) (FIPS 202)", KECCAK_ARMS[a].arm);
      check_bytes(what, got, want, 32);
    }
  }

  /* Keccak-f[1600] of the zero state: lane 0 (Keccak team intermediate values). */
  for (int a = 0; a < NARMS(KECCAK_ARMS); a++) {
    uint64_t s[25] = {0};
    KECCAK_ARMS[a].f(s);
    uint64_t want0 = 0xF1258F7940E1DDE7ULL;
    snprintf(what, sizeof what, "%s keccak_f1600: lane 0 of keccak_f(0)", KECCAK_ARMS[a].arm);
    check_words(what, s, &want0, 1);
    if (s[0] == want0) printf("ok       %s\n", what);
  }
}

/* The System V callee-saved registers: each object called through abi_check_call,
 * which sets %rbx, %rbp, %r12-%r15 to sentinels before the call and counts those
 * that differ after it; the output must also equal that of a direct call. */
static void abi_regs(void) {
  uint8_t blk[128];
  rnd_bytes(blk, 128);
  uint64_t src[24], dst[8], ref[8];
  for (int i = 0; i < 24; i++) src[i] = rnd64();
  memcpy(src + 8, blk, 128);
  catcrypt_sha512_compress(ref, src);
  long d = abi_check_call((void *)catcrypt_sha512_compress, (uint64_t)(uintptr_t)dst,
                          (uint64_t)(uintptr_t)src, 0, 0, 0);
  printf("%s callee-saved registers kept: catcrypt_sha512_compress (%ld changed)\n",
         d ? "MISMATCH" : "ok      ", d);
  if (d) failures++;
  check_words("sha512 through abi_check_call vs direct", dst, ref, 8);

  catcrypt_blake2b_compress(ref, ~0ULL, 7, 128, src);
  d = abi_check_call((void *)catcrypt_blake2b_compress, (uint64_t)(uintptr_t)dst, ~0ULL, 7,
                     128, (uint64_t)(uintptr_t)src);
  printf("%s callee-saved registers kept: catcrypt_blake2b_compress (%ld changed)\n",
         d ? "MISMATCH" : "ok      ", d);
  if (d) failures++;
  check_words("blake2b through abi_check_call vs direct", dst, ref, 8);

  uint64_t ks[25], ko[25], kr[25];
  for (int i = 0; i < 25; i++) ks[i] = rnd64();
  catcrypt_keccak_f1600(kr, ks);
  d = abi_check_call((void *)catcrypt_keccak_f1600, (uint64_t)(uintptr_t)ko,
                     (uint64_t)(uintptr_t)ks, 0, 0, 0);
  printf("%s callee-saved registers kept: catcrypt_keccak_f1600 (%ld changed)\n",
         d ? "MISMATCH" : "ok      ", d);
  if (d) failures++;
  check_words("keccak_f1600 through abi_check_call vs direct", ko, kr, 25);

  /* The narrow-width kernels: slots with zero high bits. */
  uint64_t ns[24], nd[8] = {0}, nr[8] = {0};
  for (int i = 0; i < 24; i++) ns[i] = rnd64() >> 32;
  catcrypt_sha256_compress(nr, ns);
  d = abi_check_call((void *)catcrypt_sha256_compress, (uint64_t)(uintptr_t)nd,
                     (uint64_t)(uintptr_t)ns, 0, 0, 0);
  printf("%s callee-saved registers kept: catcrypt_sha256_compress (%ld changed)\n",
         d ? "MISMATCH" : "ok      ", d);
  if (d) failures++;
  check_words("sha256 through abi_check_call vs direct", nd, nr, 8);

  uint64_t cs[16], co[16] = {0}, cr[16] = {0};
  for (int i = 0; i < 16; i++) cs[i] = rnd64() >> 32;
  catcrypt_chacha20_block(cs, cr);
  d = abi_check_call((void *)catcrypt_chacha20_block, (uint64_t)(uintptr_t)cs,
                     (uint64_t)(uintptr_t)co, 0, 0, 0);
  printf("%s callee-saved registers kept: catcrypt_chacha20_block (%ld changed)\n",
         d ? "MISMATCH" : "ok      ", d);
  if (d) failures++;
  check_words("chacha20 through abi_check_call vs direct", co, cr, 16);
}

static void random_batch(long nrand) {
  long n0 = failures;
  for (long r = 0; r < nrand; r++) {
    uint8_t blk[128];
    uint64_t h0[8];
    rnd_bytes(blk, 128);
    for (int i = 0; i < 8; i++) h0[i] = rnd64();

    uint64_t a[8], b[8], c[8];
    memcpy(a, h0, sizeof a); memcpy(b, h0, sizeof b); memcpy(c, h0, sizeof c);
    ours_sha512(a, blk);
    peer_openssl_sha512(b, blk);
    peer_hacl_sha512(c, blk);
    check_words("sha512 ours vs OpenSSL", a, b, 8);
    check_words("sha512 ours vs HACL*", a, c, 8);

    {
      uint32_t h[8], x[8], y[8];
      for (int i = 0; i < 8; i++) h[i] = x[i] = y[i] = (uint32_t)rnd64();
      ours_sha256(h, blk);
      peer_openssl_sha256(x, blk);
      peer_hacl_sha256(y, blk);
      if (memcmp(h, x, sizeof h)) { printf("MISMATCH sha256 ours vs OpenSSL\n"); failures++; }
      if (memcmp(h, y, sizeof h)) { printf("MISMATCH sha256 ours vs HACL*\n"); failures++; }

      uint32_t st[16], co[16], ch[16], cs[16];
      for (int i = 0; i < 16; i++) st[i] = (uint32_t)rnd64();
      ours_chacha20(co, st);
      peer_hacl_chacha20_block(ch, st);
      if (memcmp(co, ch, sizeof co)) { printf("MISMATCH chacha20 ours vs HACL*\n"); failures++; }
      memcpy(st, CHACHA_RFC_STATE, 4 * sizeof(uint32_t));
      ours_chacha20(co, st);
      openssl_chacha20(cs, st);
      if (memcmp(co, cs, sizeof co)) { printf("MISMATCH chacha20 ours vs OpenSSL\n"); failures++; }
    }

    uint64_t t0 = rnd64(), t1 = rnd64();
    int last = (int)(rnd64() & 1);
    memcpy(a, h0, sizeof a); memcpy(b, h0, sizeof b); memcpy(c, h0, sizeof c);
    ours_blake2b(a, blk, t0, t1, last);
    hacl_blake2b(b, blk, t0, t1, last);
    hacl_blake2b_simd256(c, blk, t0, t1, last);
    check_words("blake2b ours vs HACL*", a, b, 8);
    check_words("blake2b ours vs HACL* Simd256", a, c, 8);

    /* Rust peers: whole BLAKE2b-512 digests of a random message of 0..383 bytes against
     * OpenSSL's, which the abc vector above ties to RFC 7693. */
    {
      uint8_t msg[384], dr[64], dl[64], de[64];
      unsigned int delen = 0;
      size_t len = (size_t)(rnd64() % sizeof msg);
      rnd_bytes(msg, sizeof msg);
      rc_blake2b512(msg, len, dr);
      lc_blake2b512(msg, len, dl);
      if (evp_digest("BLAKE2B-512", msg, len, de, &delen)) {
        check_bytes("blake2b512 RustCrypto vs OpenSSL", dr, de, 64);
        check_bytes("blake2b512 libcrux vs OpenSSL", dl, de, 64);
      } else {
        check_bytes("blake2b512 RustCrypto vs libcrux", dr, dl, 64);
      }
    }

    uint64_t s[25], x[25], y[25], v2[25], v5[25];
    for (int i = 0; i < 25; i++) s[i] = x[i] = y[i] = v2[i] = v5[i] = rnd64();
    ours_keccak(s);
    peer_xkcp_keccak_f1600(x);
    peer_hacl_keccak_f1600(y);
    peer_xkcp_avx2_keccak_f1600(v2);
    peer_xkcp_avx512_keccak_f1600(v5);
    check_words("keccak_f1600 ours vs XKCP", s, x, 25);
    check_words("keccak_f1600 ours vs HACL*", s, y, 25);
    check_words("keccak_f1600 ours vs XKCP AVX2", s, v2, 25);
    check_words("keccak_f1600 ours vs XKCP AVX-512", s, v5, 25);

    /* 4-lane arms: four independent random inputs, each lane against ours. */
    {
      uint8_t blks[4][128];
      uint64_t hs[4][8], ks[4][25], w[25];
      _Alignas(32) uint64_t st[32];
      _Alignas(32) uint64_t ks4[100];
      for (int j = 0; j < 4; j++) {
        rnd_bytes(blks[j], 128);
        for (int i = 0; i < 8; i++) hs[j][i] = rnd64();
        for (int i = 0; i < 25; i++) ks[j][i] = rnd64();
        x4_set(st, 8, j, hs[j]);
        x4_set(ks4, 25, j, ks[j]);
      }
      peer_hacl_sha512_x4(st, blks[0], blks[1], blks[2], blks[3]);
      peer_hacl_keccak_x4_absorb0(ks4);
      for (int j = 0; j < 4; j++) {
        ours_sha512(hs[j], blks[j]);
        x4_get(st, 8, j, w);
        check_words("sha512 ours vs HACL* Vec256 x4 (one lane)", hs[j], w, 8);
        ours_keccak(ks[j]);
        x4_get(ks4, 25, j, w);
        check_words("keccak_f1600 ours vs HACL* Simd256 x4 (one state)", ks[j], w, 25);
      }
    }
    if (failures - n0 > 10) break;
  }
  if (failures == n0)
    printf("ok       random batch: %ld inputs per kernel, ours = every peer\n", nrand);
}

/* ---- timing -------------------------------------------------------------- */

typedef struct {
  long samples, inner;
} Cfg;

static int cmp_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return x < y ? -1 : x > y;
}

/* PER is the number of independent states one call processes (1, or 4 for the
 * 4-lane rows); the figure is cycles per call / PER. */
#define TIME_ARM_N(kernel, arm, PER, BODY)                                        \
  do {                                                                            \
    uint64_t *d_ = malloc(sizeof(uint64_t) * (size_t)cfg.samples);                \
    double div_ = 2.0 * (double)cfg.inner * (double)(PER);                        \
    for (long w_ = 0; w_ < cfg.inner; w_++) { BODY; }                             \
    for (long s_ = 0; s_ < cfg.samples; s_++) {                                   \
      uint64_t t0_ = rdtsc_start();                                               \
      for (long i_ = 0; i_ < cfg.inner; i_++) { BODY; }                           \
      uint64_t t1_ = rdtsc_end();                                                 \
      d_[s_] = t1_ - t0_;                                                         \
    }                                                                             \
    qsort(d_, (size_t)cfg.samples, sizeof *d_, cmp_u64);                          \
    printf("%s\t%s\t%.1f\t%.1f\t%s\t%d\n", kernel, arm,                           \
           (double)d_[cfg.samples / 2] / div_, (double)d_[0] / div_, label, run); \
    free(d_);                                                                     \
  } while (0)
#define TIME_ARM(kernel, arm, BODY) TIME_ARM_N(kernel, arm, 1, BODY)

static void bench(Cfg cfg, const char *label, int run) {
  uint8_t blk[128];
  rnd_bytes(blk, 128);
  printf("# kernel\tarm\tmedian_cyc\tmin_cyc\tlabel\trun\n");

  /* SHA-512: every arm takes the 128-byte block; ours loads the message words
   * big-endian inside ours_sha512_block, on every call. */
  {
    uint64_t A[24], B[24];
    memcpy(A, SHA512_IV, 64); memcpy(B, SHA512_IV, 64);
    TIME_ARM("sha512_compress", "ours", { ours_sha512_block(B, A, blk); ours_sha512_block(A, B, blk); });
    void *ctx = peer_openssl_sha512_ctx();
    TIME_ARM("sha512_compress", "openssl", { peer_openssl_sha512_ctx_step(ctx, blk); peer_openssl_sha512_ctx_step(ctx, blk); });
    free(ctx);
    uint64_t st[8];
    memcpy(st, SHA512_IV, 64);
    TIME_ARM("sha512_compress", "hacl", { peer_hacl_sha512(st, blk); peer_hacl_sha512(st, blk); });
  }

  /* SHA-512, four lanes per call (HACL* Vec256): cycles per block per lane. */
  {
    uint8_t blks[4][128];
    for (int j = 0; j < 4; j++) rnd_bytes(blks[j], 128);
    _Alignas(32) uint64_t st[32];
    for (int j = 0; j < 4; j++) x4_set(st, 8, j, SHA512_IV);
    TIME_ARM_N("sha512_compress_x4", "hacl_vec256", 4,
               { peer_hacl_sha512_x4(st, blks[0], blks[1], blks[2], blks[3]);
                 peer_hacl_sha512_x4(st, blks[0], blks[1], blks[2], blks[3]); });
  }

  /* SHA-256: every arm takes the 64-byte block and updates 32-bit chaining words;
   * ours widens state and message into the u64 slots and reads the low halves of the
   * result inside ours_sha256_block, on every call. */
  {
    uint32_t A[8];
    memcpy(A, SHA256_IV, sizeof A);
    TIME_ARM("sha256_compress", "ours", { ours_sha256_block(A, blk); ours_sha256_block(A, blk); });
    void *ctx = peer_openssl_sha256_ctx();
    TIME_ARM("sha256_compress", "openssl", { peer_openssl_sha256_ctx_step(ctx, blk); peer_openssl_sha256_ctx_step(ctx, blk); });
    free(ctx);
    uint32_t st[8];
    memcpy(st, SHA256_IV, sizeof st);
    TIME_ARM("sha256_compress", "hacl", { peer_hacl_sha256(st, blk); peer_hacl_sha256(st, blk); });
    /* libjade one-shot SHA-256 of a 55-byte message: one compression plus padding.  The digest
     * is chained into the first 32 message bytes of the next call. */
    uint8_t m[64], d[32];
    rnd_bytes(m, 64);
    TIME_ARM("sha256_compress", "libjade_sha256_55", { jade_hash_sha256_amd64_ref(d, m, 55); memcpy(m, d, 32); jade_hash_sha256_amd64_ref(d, m, 55); memcpy(m, d, 32); });
  }

  /* ChaCha20 block: 16 32-bit words in, 16 out, each call on the previous block; ours
   * widens and narrows inside ours_chacha20_block. */
  {
    uint32_t A[16], B[16];
    memcpy(A, CHACHA_RFC_STATE, sizeof A);
    TIME_ARM("chacha20_block", "ours", { ours_chacha20_block(B, A); ours_chacha20_block(A, B); });
    uint32_t X[16], Y[16];
    memcpy(X, CHACHA_RFC_STATE, sizeof X);
    TIME_ARM("chacha20_block", "hacl", { peer_hacl_chacha20_block(Y, X); peer_hacl_chacha20_block(X, Y); });
    /* The stream cipher on one running context: not the same work as a block call. */
    uint8_t x[64] = {0}, y[64];
    void *ctx = peer_openssl_chacha20_ctx();
    TIME_ARM("chacha20_block", "openssl_evp_stream", { peer_openssl_chacha20_ctx_step(ctx, y, x); peer_openssl_chacha20_ctx_step(ctx, x, y); });
    /* libjade one-shot ChaCha20 (IETF) xor of 64 bytes: one block plus the XOR; each call's
     * ciphertext is the next call's plaintext. */
    uint8_t key[32], nonce[12], p[64], q[64];
    rnd_bytes(key, 32); rnd_bytes(nonce, 12); rnd_bytes(p, 64);
    TIME_ARM("chacha20_block", "libjade_chacha20_64", { jade_stream_chacha_chacha20_ietf_amd64_ref_xor(q, p, 64, nonce, key); jade_stream_chacha_chacha20_ietf_amd64_ref_xor(p, q, 64, nonce, key); });
  }

  /* BLAKE2b: every arm takes the 128-byte block; ours copies it into the kernel's
   * input array inside ours_blake2b_block, on every call. */
  {
    uint64_t A[24], B[24];
    memcpy(A, SHA512_IV, 64); memcpy(B, SHA512_IV, 64);
    TIME_ARM("blake2b_compress", "ours", { ours_blake2b_block(B, A, blk, 128, 0, 0); ours_blake2b_block(A, B, blk, 128, 0, 0); });
    _Alignas(32) uint64_t hash16[16];
    _Alignas(32) uint64_t wv[16];
    peer_hacl_blake2b_init_rows(hash16, SHA512_IV);
    TIME_ARM("blake2b_compress", "hacl", { peer_hacl_blake2b(hash16, wv, blk, 128, 0, 0); peer_hacl_blake2b(hash16, wv, blk, 128, 0, 0); });
    peer_hacl_blake2b_init_rows(hash16, SHA512_IV);
    TIME_ARM("blake2b_compress", "hacl_simd256", { peer_hacl_blake2b_simd256(hash16, wv, blk, 128, 0, 0); peer_hacl_blake2b_simd256(hash16, wv, blk, 128, 0, 0); });
    /* Rust peers on their own state: RustCrypto runs one compression per call (counter +128,
     * flag clear); libcrux's streaming update copies the block into its buffer and
     * compresses the previous one, through one indirect call (rust_refs/lib.rs). */
    void *rc = rc_blake2b_new();
    TIME_ARM("blake2b_compress", "rustcrypto", { rc_blake2b_update_block(rc, blk); rc_blake2b_update_block(rc, blk); });
    void *lc = lc_blake2b_new();
    TIME_ARM("blake2b_compress", "libcrux", { lc_blake2b_update_block(lc, blk); lc_blake2b_update_block(lc, blk); });
  }

  /* Keccak-f[1600] */
  {
    uint64_t A[25], B[25];
    for (int i = 0; i < 25; i++) A[i] = rnd64();
    TIME_ARM("keccak_f1600", "ours", { catcrypt_keccak_f1600(B, A); catcrypt_keccak_f1600(A, B); });
    void *st = peer_xkcp_state();
    TIME_ARM("keccak_f1600", "xkcp", { peer_xkcp_state_step(st); peer_xkcp_state_step(st); });
    free(st);
    st = peer_xkcp_avx2_state();
    TIME_ARM("keccak_f1600", "xkcp_avx2", { peer_xkcp_avx2_state_step(st); peer_xkcp_avx2_state_step(st); });
    free(st);
    st = peer_xkcp_avx512_state();
    TIME_ARM("keccak_f1600", "xkcp_avx512", { peer_xkcp_avx512_state_step(st); peer_xkcp_avx512_state_step(st); });
    free(st);
    uint64_t s[25];
    for (int i = 0; i < 25; i++) s[i] = rnd64();
    TIME_ARM("keccak_f1600", "hacl", { peer_hacl_keccak_f1600(s); peer_hacl_keccak_f1600(s); });
    /* libjade one-shot SHA3-256 (ref) of a 135-byte message: one absorb, one permutation, one
     * squeeze.  The digest is chained into the first 32 message bytes of the next call. */
    uint8_t m[136], d[32];
    rnd_bytes(m, 136);
    TIME_ARM("keccak_f1600", "libjade_sha3_256_135", { jade_hash_sha3_256_amd64_ref(d, m, 135); memcpy(m, d, 32); jade_hash_sha3_256_amd64_ref(d, m, 135); memcpy(m, d, 32); });
  }

  /* Keccak-f[1600], four states per call (HACL* Simd256, absorb of a zero block
   * included): cycles per state. */
  {
    _Alignas(32) uint64_t s4[100];
    for (int i = 0; i < 100; i++) s4[i] = rnd64();
    TIME_ARM_N("keccak_f1600_x4", "hacl_simd256_absorb", 4,
               { peer_hacl_keccak_x4_absorb0(s4); peer_hacl_keccak_x4_absorb0(s4); });
  }
}

/* Compiler and flags, set by the Makefile. */
#ifndef HARNESS_CC
#define HARNESS_CC "unknown"
#endif
#ifndef HARNESS_CFLAGS
#define HARNESS_CFLAGS "unknown"
#endif
#ifndef HARNESS_SIMDFLAGS
#define HARNESS_SIMDFLAGS "unknown"
#endif

static void print_build_header(void) {
  printf("# compiler: %s\n", HARNESS_CC);
  printf("# C peers, adapters, block wrappers, harness: %s\n", HARNESS_CFLAGS);
  printf("# HACL* Simd256/Vec256 peers: %s\n", HARNESS_SIMDFLAGS);
  printf("# XKCP AVX2/AVX-512 peers: assembly (.s), assembled by the compiler above\n");
  printf("# OpenSSL peer: system libcrypto, prebuilt (%s)\n", peer_openssl_version());
  printf("# libjade arms (libjade_*): the one-shot function on a message of the length in the arm name, so the figure includes the padding (SHA-256), the absorb and squeeze (SHA3-256) or the XOR (ChaCha20) that the kernel of 'ours' does not do; objects: assembled jasminc output\n");
  printf("# ours: gen/*.o as emitted, called directly (System V; the kernels save the callee-saved registers they write)\n");
}

/* Every TIME_ARM body makes two calls; TIME_ARM divides by 2 * inner. */
int main(int argc, char **argv) {
  if (argc >= 2 && strcmp(argv[1], "conform") == 0) {
    long nrand = argc >= 3 ? atol(argv[2]) : 10000;
    print_build_header();
    vectors();
    abi_regs();
    random_batch(nrand);
    printf("%s: %d mismatch(es)\n", failures ? "FAIL" : "PASS", failures);
    return failures ? 1 : 0;
  }
  if (argc >= 2 && strcmp(argv[1], "bench") == 0) {
    Cfg cfg = {501, 500};
    int cpu = -1, run = 0;
    const char *label = "unlabelled";
    for (int i = 2; i + 1 < argc; i += 2) {
      if (!strcmp(argv[i], "--cpu")) cpu = atoi(argv[i + 1]);
      else if (!strcmp(argv[i], "--samples")) cfg.samples = atol(argv[i + 1]);
      else if (!strcmp(argv[i], "--inner")) cfg.inner = atol(argv[i + 1]);
      else if (!strcmp(argv[i], "--run")) run = atoi(argv[i + 1]);
      else if (!strcmp(argv[i], "--label")) label = argv[i + 1];
      else { fprintf(stderr, "unknown argument %s\n", argv[i]); return 2; }
    }
    if (cpu >= 0 && pin_to_cpu(cpu) != 0) fprintf(stderr, "warning: could not pin to cpu %d\n", cpu);
    /* --inner counts calls; the loop runs inner / 2 steps of two calls. */
    cfg.inner = cfg.inner > 1 ? cfg.inner / 2 : 1;
    printf("# hash_linked_compare: TSC cycles per call (two chained calls per inner step);"
           " *_x4 rows: cycles per call / 4 (per block per lane, per state)\n");
    print_build_header();
    bench(cfg, label, run);
    return 0;
  }
  fprintf(stderr, "usage: %s conform [NRAND] | bench [--cpu C] [--samples S] [--inner I] "
                  "[--run R] [--label L]\n", argv[0]);
  return 2;
}
