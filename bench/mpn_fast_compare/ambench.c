/* Unrolled-kernel bench: the unrolled front addmul_1 kernels (block-count ABI: count n/u) against
 * GMP 6.3.0 __gmpn_addmul_1. Method as fastbench.c. Output TSV: op n kernel ns ratio mism */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t limb;
limb __gmpn_addmul_1(limb *, const limb *, long, limb);
uint64_t mpn_addmul_1_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u2_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u4_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
typedef uint64_t (*kfn)(uint64_t *, uint64_t const *, uint64_t, uint64_t);
#define MAXN 4096
#define TRIALS 7
#define NCHK 20
static limb U[MAXN + 8], R0[MAXN + 8], R1[MAXN + 8], R2[MAXN + 8], V;
static volatile limb sink;
static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void fill(limb *p, long n) { for (long i = 0; i < n; i++) p[i] = rnd(); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
struct kern { const char *name; int u; kfn f; };
static struct kern ks[] = { {"u1", 1, mpn_addmul_1_u1_loop_owned}, {"u2", 2, mpn_addmul_1_u2_loop_owned},
  {"u4", 4, mpn_addmul_1_u4_loop_owned} };
#define NK (sizeof ks / sizeof ks[0])
static int check(struct kern *k, long n) {
  int bad = 0;
  for (int c = 0; c < NCHK; c++) {
    fill(U, n); fill(R0, n); V = rnd();
    if (c == 1) { memset(U, 0xff, n * 8); memset(R0, 0xff, n * 8); V = ~0ull; }
    memcpy(R1, R0, n * 8); memcpy(R2, R0, n * 8);
    R1[n] = __gmpn_addmul_1(R1, U, n, V); R2[n] = k->f(R2, U, n / k->u, V);
    if (memcmp(R1, R2, (n + 1) * 8)) bad++;
  }
  return bad;
}
#define TIME(stmt, out) do { fill(U, n); fill(R1, n); fill(R2, n); V = rnd(); long it = 1; \
  for (;;) { double t0 = now(); for (long i = 0; i < it; i++) { stmt; } double t = now() - t0; \
    if (t > 2e6 || it > (1L << 30)) break; it *= 2; } \
  double best = 1e30; for (int tr = 0; tr < TRIALS; tr++) { double t0 = now(); \
    for (long i = 0; i < it; i++) { stmt; } double t = (now() - t0) / it; if (t < best) best = t; } \
  sink += R1[0] + R2[0]; out = best; } while (0)
int main(void) {
  for (long n = 1; n <= 2048; n *= 2) {
    double tg; TIME(R1[n] = __gmpn_addmul_1(R1, U, n, V), tg);
    printf("addmul_1\t%ld\tgmp\t%.1f\t1.00\t0\n", n, tg);
    for (unsigned j = 0; j < NK; j++) {
      struct kern *k = &ks[j];
      if (n % k->u) continue;
      int bad = check(k, n); double tk; TIME(R2[n] = k->f(R2, U, n / k->u, V), tk);
      printf("addmul_1\t%ld\t%s\t%.1f\t%.2f\t%d\n", n, k->name, tk, tk / tg, bad);
    }
    fflush(stdout);
  }
  return 0;
}
