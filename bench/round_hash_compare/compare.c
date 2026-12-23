/* compare.c -- conformance and timing of the compiler's SHA-1, BLAKE3, Ascon and SipHash
 * objects against the peers of arms.h.
 *
 *   compare conform [NRAND]   published vectors, then NRAND random inputs per kernel
 *                             compared with every peer; exit 1 on any mismatch.
 *   compare bench [--cpu C] [--samples S] [--inner I] [--run R] [--label L]
 *                             TSV: kernel, arm, median and minimum TSC ticks per call.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "affinity.h"
#include "arms.h"
#include "tscbench.h"

#define SIP_LEN 64 /* message length of the timed SipHash-2-4 arms */

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd64(void) {
  uint64_t x = rng_state;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  rng_state = x;
  return x * 0x2545F4914F6CDD1DULL;
}
static void rnd_bytes(void *p, size_t n) {
  for (size_t i = 0; i < n; i++) ((uint8_t *)p)[i] = (uint8_t)rnd64();
}

static long failures, checks;
static void check(const char *what, const void *a, const void *b, size_t n) {
  checks++;
  if (memcmp(a, b, n)) {
    if (failures < 20) printf("MISMATCH %s\n", what);
    failures++;
  }
}
static void check_abi(const char *what, long n) {
  long zero = 0;
  check(what, &n, &zero, sizeof n);
}
#define ARG(p) ((uint64_t)(uintptr_t)(p))

typedef void (*sha1_fn)(uint32_t *, const uint8_t *);
typedef void (*b3_fn)(const uint32_t *, const uint8_t *, uint8_t, uint64_t, uint8_t, uint8_t *);

static const struct { const char *name; sha1_fn f; } SHA1_PEERS[] = {
    {"openssl", peer_openssl_sha1},
    {"rustcrypto", rc_sha1_compress},
    {"hacl", peer_hacl_sha1}};
static const struct { const char *name; b3_fn f; } B3_PEERS[] = {
    {"c_portable", blake3_compress_xof_portable},
    {"c_sse41", blake3_compress_xof_sse41},
    {"c_avx512", blake3_compress_xof_avx512}};

static const uint32_t SHA1_IV[5] = {0x67452301u, 0xefcdab89u, 0x98badcfeu, 0x10325476u,
                                    0xc3d2e1f0u};

/* One compression by ours, the direct call with its slot checks, and by every peer. */
static void conf_sha1(const uint32_t h[5], const uint8_t blk[64]) {
  uint32_t mine[5], other[5];
  uint64_t s[21], keep[21], o[5] = {0}, wide[5];
  memcpy(mine, h, sizeof mine);
  ours_sha1_block(mine, blk);
  for (int i = 0; i < 5; i++) s[i] = h[i];
  for (int j = 0; j < 16; j++) {
    uint32_t w;
    memcpy(&w, blk + 4 * j, 4);
    s[5 + j] = __builtin_bswap32(w);
  }
  memcpy(keep, s, sizeof s);
  catcrypt_sha1_compress(o, s);
  for (int i = 0; i < 5; i++) wide[i] = mine[i];
  check("sha1 ours direct vs wrapper", o, wide, sizeof o);
  check("sha1 ours input unchanged", s, keep, sizeof s);
  for (size_t p = 0; p < sizeof SHA1_PEERS / sizeof *SHA1_PEERS; p++) {
    memcpy(other, h, sizeof other);
    SHA1_PEERS[p].f(other, blk);
    check(SHA1_PEERS[p].name, mine, other, sizeof mine);
  }
  check_abi("sha1 callee-saved",
            abi_check_call((void *)catcrypt_sha1_compress, ARG(o), ARG(s), 0, 0, 0, 0));
}

static void conf_blake3(const uint32_t cv[8], const uint8_t blk[64], uint8_t len,
                        uint64_t counter, uint8_t flags) {
  uint8_t mine[64], other[64];
  uint64_t s[24], keep[24], o[16] = {0}, wide[16];
  ours_blake3_xof(cv, blk, len, counter, flags, mine);
  for (int i = 0; i < 8; i++) s[i] = cv[i];
  for (int j = 0; j < 16; j++) {
    uint32_t w;
    memcpy(&w, blk + 4 * j, 4);
    s[8 + j] = w;
  }
  memcpy(keep, s, sizeof s);
  catcrypt_blake3_compress(o, flags, len, counter >> 32, (uint32_t)counter, s);
  for (int i = 0; i < 16; i++) {
    uint32_t w;
    memcpy(&w, mine + 4 * i, 4);
    wide[i] = w;
  }
  check("blake3 ours direct vs wrapper", o, wide, sizeof o);
  check("blake3 ours input unchanged", s, keep, sizeof s);
  for (size_t p = 0; p < sizeof B3_PEERS / sizeof *B3_PEERS; p++) {
    B3_PEERS[p].f(cv, blk, len, counter, flags, other);
    check(B3_PEERS[p].name, mine, other, 64);
  }
  check_abi("blake3 callee-saved",
            abi_check_call((void *)catcrypt_blake3_compress, ARG(o), flags, len,
                           counter >> 32, (uint32_t)counter, ARG(s)));
}

static void conf_ascon(const uint64_t in[5]) {
  uint64_t s[5], o[5], r[5];
  memcpy(s, in, sizeof s);
  catcrypt_ascon_p12(o, s);
  check("ascon_p12 input unchanged", s, in, sizeof s);
  memcpy(r, in, sizeof r);
  rc_ascon_p12(r);
  check("ascon_p12 ascon-core", o, r, sizeof o);
  catcrypt_ascon_p8(o, s);
  check("ascon_p8 input unchanged", s, in, sizeof s);
  memcpy(r, in, sizeof r);
  rc_ascon_p8(r);
  check("ascon_p8 ascon-core", o, r, sizeof o);
  check_abi("ascon_p12 callee-saved",
            abi_check_call((void *)catcrypt_ascon_p12, ARG(o), ARG(s), 0, 0, 0, 0));
  check_abi("ascon_p8 callee-saved",
            abi_check_call((void *)catcrypt_ascon_p8, ARG(o), ARG(s), 0, 0, 0, 0));
}

/* SipRound as in the SipHash paper, the oracle of the single compressions. */
#define ROTL(x, b) (((x) << (b)) | ((x) >> (64 - (b))))
static void sip_compress_text(uint64_t v[4], uint64_t m, int rounds) {
  v[3] ^= m;
  for (int i = 0; i < rounds; i++) {
    v[0] += v[1]; v[1] = ROTL(v[1], 13); v[1] ^= v[0]; v[0] = ROTL(v[0], 32);
    v[2] += v[3]; v[3] = ROTL(v[3], 16); v[3] ^= v[2];
    v[0] += v[3]; v[3] = ROTL(v[3], 21); v[3] ^= v[0];
    v[2] += v[1]; v[1] = ROTL(v[1], 17); v[1] ^= v[2]; v[2] = ROTL(v[2], 32);
  }
  v[0] ^= m;
}

static void conf_sip_compress(const uint64_t in[4], uint64_t m) {
  uint64_t s[4], o[4], r[4];
  memcpy(s, in, sizeof s);
  catcrypt_siphash_c2(o, m, s);
  memcpy(r, in, sizeof r);
  sip_compress_text(r, m, 2);
  check("siphash_c2 text", o, r, sizeof o);
  catcrypt_siphash_c4(o, m, s);
  memcpy(r, in, sizeof r);
  sip_compress_text(r, m, 4);
  check("siphash_c4 text", o, r, sizeof o);
  check("siphash input unchanged", s, in, sizeof s);
  check_abi("siphash_c2 callee-saved",
            abi_check_call((void *)catcrypt_siphash_c2, ARG(o), m, ARG(s), 0, 0, 0));
  check_abi("siphash_c4 callee-saved",
            abi_check_call((void *)catcrypt_siphash_c4, ARG(o), m, ARG(s), 0, 0, 0));
}

static uint64_t ref_siphash24(const uint8_t key[16], const uint8_t *msg, size_t len) {
  uint64_t r;
  siphash(msg, len, key, (uint8_t *)&r, 8);
  return r;
}

static void conf_sip_hash(const uint8_t key[16], const uint8_t *msg, size_t len) {
  uint64_t mine = ours_siphash24(key, msg, len);
  uint64_t r = ref_siphash24(key, msg, len);
  check("siphash24 reference C", &mine, &r, 8);
  r = peer_openssl_siphash(key, msg, len);
  check("siphash24 openssl", &mine, &r, 8);
  r = rs_siphash24(key, msg, len);
  check("siphash24 std", &mine, &r, 8);
}

static void vectors(void) {
  /* FIPS 180-4 example: SHA-1("abc"). */
  uint8_t blk[64] = {'a', 'b', 'c', 0x80};
  blk[63] = 24;
  static const uint32_t abc[5] = {0xa9993e36u, 0x4706816au, 0xba3e2571u, 0x7850c26cu,
                                  0x9cd0d89du};
  uint32_t h[5];
  memcpy(h, SHA1_IV, sizeof h);
  ours_sha1_block(h, blk);
  check("sha1 vector abc (ours)", h, abc, sizeof abc);
  conf_sha1(SHA1_IV, blk);

  /* BLAKE3 of the empty input: one compression, flags CHUNK_START | CHUNK_END | ROOT. */
  static const uint32_t iv[8] = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
                                 0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
  static const uint8_t empty[32] = {
      0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36,
      0xdc, 0xc9, 0x49, 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a,
      0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62};
  uint8_t zero[64] = {0}, out[64];
  ours_blake3_xof(iv, zero, 0, 0, 1 | 2 | 8, out);
  check("blake3 vector empty (ours)", out, empty, 32);
  conf_blake3(iv, zero, 0, 0, 1 | 2 | 8);

  /* SipHash paper, appendix A: key 00..0f, message 00..0e. */
  uint8_t key[16], msg[15];
  for (int i = 0; i < 16; i++) key[i] = (uint8_t)i;
  for (int i = 0; i < 15; i++) msg[i] = (uint8_t)i;
  uint64_t want = 0xa129ca6149be45e5ULL, got = ours_siphash24(key, msg, 15);
  check("siphash24 vector (ours)", &got, &want, 8);
  conf_sip_hash(key, msg, 15);
}

static void random_batch(long n) {
  for (long t = 0; t < n; t++) {
    uint32_t h[8];
    uint8_t blk[64], key[16], msg[256];
    uint64_t st[5];
    rnd_bytes(h, sizeof h);
    rnd_bytes(blk, sizeof blk);
    conf_sha1(h, blk);
    conf_blake3(h, blk, (uint8_t)(rnd64() % 65), rnd64(), (uint8_t)(rnd64() & 0x7f));
    rnd_bytes(st, sizeof st);
    conf_ascon(st);
    conf_sip_compress(st, rnd64());
    rnd_bytes(key, sizeof key);
    rnd_bytes(msg, sizeof msg);
    conf_sip_hash(key, msg, (size_t)t % (sizeof msg + 1));
  }
}

/* ---- timing: two chained calls per inner step ---------------------------- */

static int cmpd(const void *x, const void *y) {
  double a = *(const double *)x, b = *(const double *)y;
  return (a > b) - (a < b);
}

static long samples = 501, inner = 500;
static int run_no;
static const char *label = "unlabelled";
static double *buf;

#define TIME_ARM(kernel, arm, body)                                             \
  do {                                                                          \
    for (long w = 0; w < 20 * inner; w++) { body; }                             \
    for (long s = 0; s < samples; s++) {                                        \
      uint64_t t0 = rdtsc_start();                                              \
      for (long i = 0; i < inner; i++) {                                        \
        body;                                                                   \
        __asm__ __volatile__("" ::: "memory");                                  \
      }                                                                         \
      uint64_t t1 = rdtsc_end();                                                \
      buf[s] = (double)(t1 - t0) / (2.0 * inner);                               \
    }                                                                           \
    qsort(buf, (size_t)samples, sizeof *buf, cmpd);                             \
    printf("%d\t%s\t%s\t%.1f\t%.1f\t%s\n", run_no, kernel, arm,                \
           buf[samples / 2], buf[0], label);                                    \
    fflush(stdout);                                                             \
  } while (0)

static void bench(void) {
  buf = malloc((size_t)samples * sizeof *buf);
  uint8_t blk[64], key[16], msg[SIP_LEN];
  rnd_bytes(blk, sizeof blk);
  rnd_bytes(key, sizeof key);
  rnd_bytes(msg, sizeof msg);
  printf("run\tkernel\tarm\tmedian\tmin\tlabel\n");

  uint32_t h[5];
  memcpy(h, SHA1_IV, sizeof h);
  TIME_ARM("sha1_compress", "ours", (ours_sha1_block(h, blk), ours_sha1_block(h, blk)));
  TIME_ARM("sha1_compress", "openssl", (peer_openssl_sha1(h, blk), peer_openssl_sha1(h, blk)));
  TIME_ARM("sha1_compress", "rustcrypto", (rc_sha1_compress(h, blk), rc_sha1_compress(h, blk)));
  TIME_ARM("sha1_compress", "hacl", (peer_hacl_sha1(h, blk), peer_hacl_sha1(h, blk)));

  /* The first 32 bytes of each output are the chaining words of the next call. */
  uint32_t cv[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  uint8_t out[64];
#define B3(f) (f(cv, blk, 64, 7, 1, out), memcpy(cv, out, 32))
  TIME_ARM("blake3_compress", "ours", (B3(ours_blake3_xof), B3(ours_blake3_xof)));
  TIME_ARM("blake3_compress", "c_portable",
           (B3(blake3_compress_xof_portable), B3(blake3_compress_xof_portable)));
  TIME_ARM("blake3_compress", "c_sse41",
           (B3(blake3_compress_xof_sse41), B3(blake3_compress_xof_sse41)));
  TIME_ARM("blake3_compress", "c_avx512",
           (B3(blake3_compress_xof_avx512), B3(blake3_compress_xof_avx512)));

  uint64_t a[5], b[5];
  rnd_bytes(a, sizeof a);
  TIME_ARM("ascon_p12", "ours", (catcrypt_ascon_p12(b, a), catcrypt_ascon_p12(a, b)));
  TIME_ARM("ascon_p12", "ascon_core", (rc_ascon_p12(a), rc_ascon_p12(a)));
  TIME_ARM("ascon_p8", "ours", (catcrypt_ascon_p8(b, a), catcrypt_ascon_p8(a, b)));
  TIME_ARM("ascon_p8", "ascon_core", (rc_ascon_p8(a), rc_ascon_p8(a)));

  /* Each hash is written into the first word of the message of the next call. */
#define SIP(f)                                  \
  do {                                          \
    uint64_t r = f(key, msg, SIP_LEN);          \
    memcpy(msg, &r, 8);                         \
  } while (0)
  TIME_ARM("siphash24_64B", "ours", SIP(ours_siphash24); SIP(ours_siphash24));
  TIME_ARM("siphash24_64B", "reference_c", SIP(ref_siphash24); SIP(ref_siphash24));
  TIME_ARM("siphash24_64B", "openssl", SIP(peer_openssl_siphash); SIP(peer_openssl_siphash));
  TIME_ARM("siphash24_64B", "rust_std", SIP(rs_siphash24); SIP(rs_siphash24));
  free(buf);
}

int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "conform")) {
    long n = argc >= 3 ? atol(argv[2]) : 10000;
    printf("# compiler: %s; flags: %s\n", HARNESS_CC, HARNESS_CFLAGS);
    printf("# %s\n", peer_openssl_version());
    vectors();
    random_batch(n);
    printf("random inputs per kernel: %ld; checks: %ld; mismatches: %ld\n", n, checks,
           failures);
    printf("%s\n", failures ? "FAIL" : "PASS");
    return failures ? 1 : 0;
  }
  if (argc >= 2 && !strcmp(argv[1], "bench")) {
    int cpu = -1;
    for (int i = 2; i + 1 < argc; i += 2) {
      if (!strcmp(argv[i], "--cpu")) cpu = atoi(argv[i + 1]);
      else if (!strcmp(argv[i], "--samples")) samples = atol(argv[i + 1]);
      else if (!strcmp(argv[i], "--inner")) inner = atol(argv[i + 1]);
      else if (!strcmp(argv[i], "--run")) run_no = atoi(argv[i + 1]);
      else if (!strcmp(argv[i], "--label")) label = argv[i + 1];
      else { fprintf(stderr, "unknown argument %s\n", argv[i]); return 2; }
    }
    if (cpu >= 0 && pin_to_cpu(cpu) != 0) fprintf(stderr, "warning: could not pin\n");
    printf("# round_hash_compare: TSC ticks per call\n");
    printf("# compiler: %s; flags: %s; %s\n", HARNESS_CC, HARNESS_CFLAGS,
           peer_openssl_version());
    bench();
    return 0;
  }
  fprintf(stderr, "usage: %s conform [NRAND] | bench [--cpu C] [--samples S] [--inner I] "
                  "[--run R] [--label L]\n", argv[0]);
  return 2;
}
