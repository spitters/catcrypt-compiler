#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <x86intrin.h>
extern void ours_x25519(uint64_t *sk_out, uint64_t *pk);
extern int jade_scalarmult_curve25519_amd64_ref5(uint8_t *q, uint8_t *n, uint8_t *p);
extern int jade_scalarmult_curve25519_amd64_mulx(uint8_t *q, uint8_t *n, uint8_t *p);
extern int sodium_init(void);
extern int crypto_scalarmult(unsigned char *q, const unsigned char *n, const unsigned char *p);
static uint8_t q4[32];
static int cmp(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
#define N 101
#define REP 20
int main(void) {
  uint8_t sk[32], pk[32], q1[32], q2[32], q3[32]; uint64_t w[32], wp[32];
  if (sodium_init() < 0) return 2;
  srand(1);
  int bad = 0;
  for (int t = 0; t < 200; t++) {
    for (int i = 0; i < 32; i++) { sk[i] = rand(); pk[i] = rand(); }
    pk[31] &= 127;
    for (int i = 0; i < 32; i++) { w[i] = sk[i]; wp[i] = pk[i]; }
    ours_x25519(w, wp);
    for (int i = 0; i < 32; i++) q1[i] = (uint8_t)w[i];
    jade_scalarmult_curve25519_amd64_ref5(q2, sk, pk);
    jade_scalarmult_curve25519_amd64_mulx(q3, sk, pk);
    crypto_scalarmult(q4, sk, pk);
    if (memcmp(q1, q2, 32) || memcmp(q2, q3, 32) || memcmp(q3, q4, 32)) bad++;
  }
  printf("# conformance: %d of 200 random inputs differ\n", bad);
  uint64_t s[4][N];
  for (int r = 0; r < N; r++) {
    uint64_t t0, t1;
    t0 = __rdtsc(); for (int k = 0; k < REP; k++) { for (int i = 0; i < 32; i++) { w[i] = sk[i]; } ours_x25519(w, wp); } t1 = __rdtsc(); s[0][r] = (t1 - t0) / REP;
    t0 = __rdtsc(); for (int k = 0; k < REP; k++) jade_scalarmult_curve25519_amd64_ref5(q2, sk, pk); t1 = __rdtsc(); s[1][r] = (t1 - t0) / REP;
    t0 = __rdtsc(); for (int k = 0; k < REP; k++) jade_scalarmult_curve25519_amd64_mulx(q3, sk, pk); t1 = __rdtsc(); s[2][r] = (t1 - t0) / REP;
    t0 = __rdtsc(); for (int k = 0; k < REP; k++) crypto_scalarmult(q4, sk, pk); t1 = __rdtsc(); s[3][r] = (t1 - t0) / REP;
  }
  const char *nm[4] = {"ours", "libjade_ref5", "libjade_mulx", "libsodium"};
  for (int a = 0; a < 4; a++) { qsort(s[a], N, 8, cmp); printf("x25519\t%s\t%llu\n", nm[a], (unsigned long long)s[a][N / 2]); }
  return bad != 0;
}
