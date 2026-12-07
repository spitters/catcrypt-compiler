/* refs_hacl_chacha20.c -- adapter to HACL*'s ChaCha20 block core (testing
 * infrastructure).
 *
 * Hacl_Chacha20.c of libcrux sys/hacl/c is included unchanged.  Its block core
 * chacha20_core (copy of the state, ten double rounds, feed-forward) is static, so
 * this translation unit exports it as peer_hacl_chacha20_block(out, st): the 16
 * state words of st in, the keystream block out, at counter offset 0.  It is reached
 * by an external call, as our object is.
 */
#include "Hacl_Chacha20.c"

void peer_hacl_chacha20_block(uint32_t out[16], const uint32_t st[16]);

void peer_hacl_chacha20_block(uint32_t out[16], const uint32_t st[16]) {
  chacha20_core(out, (uint32_t *)st, 0U);
}
