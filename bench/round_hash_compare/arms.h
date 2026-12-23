/* arms.h -- the arms of round_hash_compare.
 *
 * ours_*: the compiler's ELF objects (symbols catcrypt_*) under the System V convention.
 * The wrappers (tramp.c) give them the interface of the peers. */
#ifndef ROUND_HASH_ARMS_H
#define ROUND_HASH_ARMS_H

#include <stddef.h>
#include <stdint.h>

/* The objects.  32-bit words sit in 64-bit slots with zero high bits, the entry values of
 * the output slots included.  Inputs and outputs are disjoint. */
/* o: 5 words; s: 5 chaining words, then 16 message words. */
void catcrypt_sha1_compress(uint64_t o[5], const uint64_t s[21]);
/* o: 16 words (extended output); s: 8 chaining words, then 16 message words. */
void catcrypt_blake3_compress(uint64_t o[16], uint64_t flags, uint64_t block_len,
                              uint64_t counter_hi, uint64_t counter_lo, const uint64_t s[24]);
/* o: the permuted state; s: the state x0..x4. */
void catcrypt_ascon_p12(uint64_t o[5], const uint64_t s[5]);
void catcrypt_ascon_p8(uint64_t o[5], const uint64_t s[5]);
/* v3 ^= m, 2 or 4 SipRounds, v0 ^= m, from the state s into o. */
void catcrypt_siphash_c2(uint64_t o[4], uint64_t m, const uint64_t s[4]);
void catcrypt_siphash_c4(uint64_t o[4], uint64_t m, const uint64_t s[4]);

/* Wrappers (tramp.c). */
void ours_sha1_block(uint32_t h[5], const uint8_t blk[64]);
/* out[64] := BLAKE3 compression of blk under cv, as blake3_compress_xof_*. */
void ours_blake3_xof(const uint32_t cv[8], const uint8_t blk[64], uint8_t block_len,
                     uint64_t counter, uint8_t flags, uint8_t out[64]);
/* SipHash-2-4 composed from catcrypt_siphash_c2 (compression, one call per message word
 * and one for the last word) and catcrypt_siphash_c4 at m = 0 (finalisation). */
uint64_t ours_siphash24(const uint8_t key[16], const uint8_t *msg, size_t len);

/* Call fn(a0, ..., a5) with sentinels in the six callee-saved registers; the number of
 * them that differ after the return. */
long abi_check_call(void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                    uint64_t a4, uint64_t a5);

/* SHA-1 peers (refs.c, rust_refs/lib.rs). */
void peer_openssl_sha1(uint32_t h[5], const uint8_t blk[64]);
void peer_hacl_sha1(uint32_t h[5], const uint8_t blk[64]);
void rc_sha1_compress(uint32_t h[5], const uint8_t blk[64]);

/* BLAKE3 peers: the C implementation shipped in the blake3 crate. */
void blake3_compress_xof_portable(const uint32_t cv[8], const uint8_t blk[64],
                                  uint8_t block_len, uint64_t counter, uint8_t flags,
                                  uint8_t out[64]);
void blake3_compress_xof_sse41(const uint32_t cv[8], const uint8_t blk[64],
                               uint8_t block_len, uint64_t counter, uint8_t flags,
                               uint8_t out[64]);
void blake3_compress_xof_avx512(const uint32_t cv[8], const uint8_t blk[64],
                                uint8_t block_len, uint64_t counter, uint8_t flags,
                                uint8_t out[64]);

/* Ascon peers (rust_refs/lib.rs): the permutation of the ascon-core crate, in place. */
void rc_ascon_p12(uint64_t s[5]);
void rc_ascon_p8(uint64_t s[5]);

/* SipHash-2-4 peers: the reference C (siphash.c), OpenSSL's SIPHASH MAC (refs.c) and
 * std::hash::SipHasher (rust_refs/lib.rs). */
int siphash(const uint8_t *in, const size_t inlen, const uint8_t *k, uint8_t *out,
            const size_t outlen);
uint64_t peer_openssl_siphash(const uint8_t key[16], const uint8_t *msg, size_t len);
uint64_t rs_siphash24(const uint8_t key[16], const uint8_t *msg, size_t len);

const char *peer_openssl_version(void);

#endif
