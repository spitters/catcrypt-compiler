/* refs.c -- the C adapters of the OpenSSL and HACL* peers. */
#include <openssl/core_names.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/params.h>
#include <openssl/sha.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "internal/Hacl_Hash_SHA1.h"
#include "arms.h"

const char *peer_openssl_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

void peer_openssl_sha1(uint32_t h[5], const uint8_t blk[64]) {
  SHA_CTX c;
  c.h0 = h[0]; c.h1 = h[1]; c.h2 = h[2]; c.h3 = h[3]; c.h4 = h[4];
  SHA1_Transform(&c, blk);
  h[0] = c.h0; h[1] = c.h1; h[2] = c.h2; h[3] = c.h3; h[4] = c.h4;
}

void peer_hacl_sha1(uint32_t h[5], const uint8_t blk[64]) {
  Hacl_Hash_SHA1_update_multi(h, (uint8_t *)blk, 1U);
}

uint64_t peer_openssl_siphash(const uint8_t key[16], const uint8_t *msg, size_t len) {
  static EVP_MAC_CTX *ctx;
  if (!ctx) {
    EVP_MAC *mac = EVP_MAC_fetch(NULL, "SIPHASH", NULL);
    ctx = mac ? EVP_MAC_CTX_new(mac) : NULL;
    if (!ctx) { fprintf(stderr, "OpenSSL SIPHASH unavailable\n"); exit(2); }
  }
  size_t size = 8, outl = 0;
  OSSL_PARAM params[2] = {OSSL_PARAM_construct_size_t(OSSL_MAC_PARAM_SIZE, &size),
                          OSSL_PARAM_construct_end()};
  uint8_t out[8];
  if (!EVP_MAC_init(ctx, key, 16, params) || !EVP_MAC_update(ctx, msg, len) ||
      !EVP_MAC_final(ctx, out, &outl, sizeof out) || outl != 8) {
    fprintf(stderr, "OpenSSL SIPHASH error\n");
    exit(2);
  }
  uint64_t r;
  memcpy(&r, out, 8);
  return r;
}
