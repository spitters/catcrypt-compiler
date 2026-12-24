/* arms.h -- the arms of hash_linked_compare.
 *
 * ours: the compiler's objects in gen/ (symbols catcrypt_*), called directly under the
 *       System V convention, and for SHA-512, SHA-256 and BLAKE2b through the block
 *       wrappers of tramp.c, which take the message block; the ChaCha20 arm goes
 *       through a wrapper of tramp.c on 32-bit words.
 * peers: OpenSSL (system libcrypto), HACL* (libcrux vendored C, portable and 256-bit
 *        vector), XKCP (opt64, AVX2, AVX-512).
 */
#ifndef HASH_LINKED_ARMS_H
#define HASH_LINKED_ARMS_H

#include <stdint.h>

/* SHA-512 compression: h[0..8) := compress(hm[0..8), hm[8..24)), where hm[0..8)
 * are the chaining words and hm[8..24) the 16 message words (big-endian loads
 * of the 128-byte block).  h and hm are disjoint. */
void catcrypt_sha512_compress(uint64_t h[8], const uint64_t hm[24]);

/* BLAKE2b compression F (RFC 7693 3.2): h[0..8) := F(hm[0..8), hm[8..24), t, f)
 * with t = (t0, t1) and the flag words (f0, 0); message words are little-endian
 * loads of the block.  Register order: h %rdi, f0 %rsi, t1 %rdx, t0 %rcx,
 * hm %r8. */
void catcrypt_blake2b_compress(uint64_t h[8], uint64_t f0, uint64_t t1, uint64_t t0,
                               const uint64_t hm[24]);

/* Keccak-f[1600]: dst := keccak_f(src), lane (x, y) at index 5y + x. */
void catcrypt_keccak_f1600(uint64_t dst[25], const uint64_t src[25]);

/* SHA-256 compression at the u64-slot layout: as SHA-512 on 32-bit words, each held
 * in a 64-bit slot with zero high bits.  h and hm are disjoint. */
void catcrypt_sha256_compress(uint64_t h[8], const uint64_t hm[24]);

/* ChaCha20 block (RFC 8439 2.3): o := block(s), 16 state words in and out, in u64
 * slots with zero high bits (also the entry values of o).  The state comes first
 * (%rdi), the output second (%rsi).  s and o are disjoint. */
void catcrypt_chacha20_block(uint64_t o[16], const uint64_t s[16]);

/* Conformance only (tramp.c): call fn(a0, a1, a2, a3, a4) with sentinels in the six
 * callee-saved registers; the number of them that differ after the return. */
long abi_check_call(void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                    uint64_t a4);

/* Block wrappers (tramp.c): src[0..8) holds the chaining words; the wrapper loads the
 * 16 message words of blk into src[8..24) (big-endian for SHA-512, little-endian for
 * BLAKE2b) and calls the kernel, which writes dst[0..8).  dst and src are disjoint. */
void ours_sha512_block(uint64_t *dst, uint64_t src[24], const uint8_t blk[128]);
void ours_blake2b_block(uint64_t *dst, uint64_t src[24], const uint8_t blk[128],
                        uint64_t t0, uint64_t t1, uint64_t f0);

/* Wrappers of the narrow-width kernels (tramp.c) on 32-bit words, as the peers: the
 * state and message words are widened into 64-bit slots and the low halves of the
 * result slots are returned, in place in h for SHA-256 (big-endian message loads
 * of the 64-byte block). */
void ours_sha256_block(uint32_t h[8], const uint8_t blk[64]);
void ours_chacha20_block(uint32_t out[16], const uint32_t st[16]);

/* SHA-256 peers (refs.c). */
void peer_openssl_sha256(uint32_t h[8], const uint8_t blk[64]);
void peer_hacl_sha256(uint32_t h[8], const uint8_t blk[64]);
void *peer_openssl_sha256_ctx(void);
void peer_openssl_sha256_ctx_step(void *ctx, const uint8_t blk[64]);

/* ChaCha20: HACL*'s block core (refs_hacl_chacha20.c) on the 16 state words. */
void peer_hacl_chacha20_block(uint32_t out[16], const uint32_t st[16]);

/* OpenSSL EVP_chacha20 (refs.c), a stream cipher.  peer_openssl_chacha20_block gives
 * the block of a state whose words 0..3 are the standard constants, by a new key and
 * IV setup and 64 zero bytes (conformance); it returns 0 on an OpenSSL error.
 * peer_openssl_chacha20_ctx_step encrypts 64 bytes on one running context (timing:
 * not the same work as one block call). */
int peer_openssl_chacha20_block(uint32_t out[16], const uint32_t st[16]);
void *peer_openssl_chacha20_ctx(void);
void peer_openssl_chacha20_ctx_step(void *ctx, uint8_t out[64], const uint8_t in[64]);

/* Peers (refs.c). */
void peer_openssl_sha512(uint64_t h[8], const uint8_t blk[128]);
void peer_hacl_sha512(uint64_t h[8], const uint8_t blk[128]);
void peer_hacl_blake2b(uint64_t hash16[16], uint64_t wv[16], const uint8_t blk[128],
                       uint64_t t0, uint64_t t1, int last);
void peer_hacl_blake2b_init_rows(uint64_t hash16[16], const uint64_t h[8]);
void peer_xkcp_keccak_f1600(uint64_t lanes[25]);
void peer_xkcp_avx2_keccak_f1600(uint64_t lanes[25]);
void peer_xkcp_avx512_keccak_f1600(uint64_t lanes[25]);
void peer_hacl_keccak_f1600(uint64_t lanes[25]);

/* HACL* 256-bit vector peers (refs_hacl_blake2b_simd256.c, refs_hacl_vec256.c).  All
 * array arguments are 32-byte aligned.
 *
 * BLAKE2b Simd256: hash16 and wv as for peer_hacl_blake2b (row r of the vector state
 * is words 4r..4r+3, so peer_hacl_blake2b_init_rows sets it up).
 * SHA-512 x4: st[4i + j] is chaining word i of lane j; one compression per lane, of
 * the block b_j.
 * Keccak-f x4: st[4i + j] is lane i of state j; the call XORs one 168-byte block of
 * zeros into each state and permutes the four states (HACL* exports no 4-way
 * permutation alone). */
void peer_hacl_blake2b_simd256(uint64_t hash16[16], uint64_t wv[16], const uint8_t blk[128],
                               uint64_t t0, uint64_t t1, int last);
void peer_hacl_sha512_x4(uint64_t st[32], const uint8_t *b0, const uint8_t *b1,
                         const uint8_t *b2, const uint8_t *b3);
void peer_hacl_keccak_x4_absorb0(uint64_t st[100]);

/* Rust BLAKE2b peers (rust_refs/lib.rs, static library build/rust/release/libhash_rust_refs.a).
 * rc_*: RustCrypto blake2 0.10.6 (unverified); lc_*: libcrux-blake2 (Rust generated from
 * HACL*, verified).  *_update_block advances the peer's own state by one 128-byte block;
 * *_blake2b512 is the whole BLAKE2b-512 digest, used for conformance. */
void *rc_blake2b_new(void);
void rc_blake2b_update_block(void *st, const uint8_t blk[128]);
void rc_blake2b512(const uint8_t *msg, size_t len, uint8_t out[64]);
void *lc_blake2b_new(void);
void lc_blake2b_update_block(void *st, const uint8_t blk[128]);
void lc_blake2b512(const uint8_t *msg, size_t len, uint8_t out[64]);

/* Resident-state entry points for timing (refs.c). */
void *peer_openssl_sha512_ctx(void);
void peer_openssl_sha512_ctx_step(void *ctx, const uint8_t blk[128]);
void *peer_xkcp_state(void);
void peer_xkcp_state_step(void *st);
void *peer_xkcp_avx2_state(void);
void peer_xkcp_avx2_state_step(void *st);
void *peer_xkcp_avx512_state(void);
void peer_xkcp_avx512_state_step(void *st);

/* One-shot digests through OpenSSL EVP, to cross-check the literal vectors. */
int evp_digest(const char *name, const uint8_t *msg, unsigned long len, uint8_t *out,
               unsigned *outlen);

/* libjade (formosa-crypto, Jasmin, verified in EasyCrypt) one-shot entry points, assembled
 * from the vendored jasminc output (objects of LIBJADE_OBJ in the Makefile).  Each returns 0.
 * sha256: out[32] := SHA-256(in[0..length)); sha3_256: out[32] := SHA3-256(in[0..length));
 * chacha20_xor: ct[0..length) := pt XOR ChaCha20 keystream (IETF, 12-byte nonce, 32-byte key,
 * block counter 0).  The prototypes follow libjade's headers (non-const pointers). */
int jade_hash_sha256_amd64_ref(uint8_t *out, uint8_t *in, uint64_t length);
int jade_hash_sha3_256_amd64_ref(uint8_t *out, uint8_t *in, uint64_t length);
int jade_stream_chacha_chacha20_ietf_amd64_ref_xor(uint8_t *ciphertext, uint8_t *plaintext,
                                                   uint64_t length, uint8_t *nonce,
                                                   uint8_t *key);

/* Version string of the libcrypto the harness runs against. */
const char *peer_openssl_version(void);

#endif
