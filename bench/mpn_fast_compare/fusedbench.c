/* Basecase bench: run 1's unrolled kernels exported with adcOfFused ("adc") against the same front
 * programs exported without it ("adcx", objects of MpnFusedUnrollFront, symbols renamed with a _F
 * suffix), against GMP 6.3.0. Method as fastbench.c (outputs compared with GMP on NCHK inputs,
 * random and all ones; min over TRIALS of a ~2 ms batch). Output TSV: op n u variant ns ratio mism */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t limb;
limb __gmpn_add_n(limb *, const limb *, const limb *, long);
limb __gmpn_sub_n(limb *, const limb *, const limb *, long);
limb __gmpn_addmul_1(limb *, const limb *, long, limb);
limb __gmpn_submul_1(limb *, const limb *, long, limb);
uint64_t mpn_add_n_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_add_n_u1_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_add_n_u2_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_add_n_u2_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_add_n_u4_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_add_n_u4_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_add_n_u8_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u1_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u2_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u2_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u4_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u4_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u8_loop_owned_F(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_addmul_1_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u1_loop_owned_F(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u2_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u2_loop_owned_F(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u4_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u4_loop_owned_F(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u8_loop_owned_F(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_submul_1_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_submul_1_u1_loop_owned_F(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_submul_1_u2_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_submul_1_u2_loop_owned_F(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_submul_1_u4_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_submul_1_u4_loop_owned_F(uint64_t *, uint64_t const *, uint64_t, uint64_t);
typedef uint64_t (*f2)(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
typedef uint64_t (*f1)(uint64_t *, uint64_t const *, uint64_t, uint64_t);
struct kern { const char *op; int u; const char *var; void *f; };
static struct kern ks[] = {
  {"add_n", 1, "adc", (void *)mpn_add_n_u1_loop_owned},
  {"add_n", 1, "adcx", (void *)mpn_add_n_u1_loop_owned_F},
  {"add_n", 2, "adc", (void *)mpn_add_n_u2_loop_owned},
  {"add_n", 2, "adcx", (void *)mpn_add_n_u2_loop_owned_F},
  {"add_n", 4, "adc", (void *)mpn_add_n_u4_loop_owned},
  {"add_n", 4, "adcx", (void *)mpn_add_n_u4_loop_owned_F},
  {"add_n", 8, "adcx", (void *)mpn_add_n_u8_loop_owned_F},
  {"sub_n", 1, "adc", (void *)mpn_sub_n_u1_loop_owned},
  {"sub_n", 1, "adcx", (void *)mpn_sub_n_u1_loop_owned_F},
  {"sub_n", 2, "adc", (void *)mpn_sub_n_u2_loop_owned},
  {"sub_n", 2, "adcx", (void *)mpn_sub_n_u2_loop_owned_F},
  {"sub_n", 4, "adc", (void *)mpn_sub_n_u4_loop_owned},
  {"sub_n", 4, "adcx", (void *)mpn_sub_n_u4_loop_owned_F},
  {"sub_n", 8, "adcx", (void *)mpn_sub_n_u8_loop_owned_F},
  {"addmul_1", 1, "adc", (void *)mpn_addmul_1_u1_loop_owned},
  {"addmul_1", 1, "adcx", (void *)mpn_addmul_1_u1_loop_owned_F},
  {"addmul_1", 2, "adc", (void *)mpn_addmul_1_u2_loop_owned},
  {"addmul_1", 2, "adcx", (void *)mpn_addmul_1_u2_loop_owned_F},
  {"addmul_1", 4, "adc", (void *)mpn_addmul_1_u4_loop_owned},
  {"addmul_1", 4, "adcx", (void *)mpn_addmul_1_u4_loop_owned_F},
  {"addmul_1", 8, "adcx", (void *)mpn_addmul_1_u8_loop_owned_F},
  {"submul_1", 1, "adc", (void *)mpn_submul_1_u1_loop_owned},
  {"submul_1", 1, "adcx", (void *)mpn_submul_1_u1_loop_owned_F},
  {"submul_1", 2, "adc", (void *)mpn_submul_1_u2_loop_owned},
  {"submul_1", 2, "adcx", (void *)mpn_submul_1_u2_loop_owned_F},
  {"submul_1", 4, "adc", (void *)mpn_submul_1_u4_loop_owned},
  {"submul_1", 4, "adcx", (void *)mpn_submul_1_u4_loop_owned_F} };
#define NK (sizeof ks / sizeof ks[0])
#define MAXN 4096
#define TRIALS 7
#define NCHK 20
static limb A[MAXN + 8], B[MAXN + 8], R0[MAXN + 8], R1[MAXN + 8], R2[MAXN + 8], V;
static volatile limb sink;
static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void fill(limb *p, long n) { for (long i = 0; i < n; i++) p[i] = rnd(); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int isbin(const char *op) { return op[0] == 'a' && op[3] == '_' && op[4] == 'n' || op[0] == 's' && op[3] == '_' && op[4] == 'n'; }
static limb gmp(const char *op, limb *r, long n) {
  if (!strcmp(op, "add_n")) return __gmpn_add_n(r, A, B, n);
  if (!strcmp(op, "sub_n")) return __gmpn_sub_n(r, A, B, n);
  if (!strcmp(op, "addmul_1")) return __gmpn_addmul_1(r, A, n, V);
  return __gmpn_submul_1(r, A, n, V);
}
static limb run(struct kern *k, limb *r, long n) {
  if (isbin(k->op)) return ((f2)k->f)(r, A, B, n / k->u);
  return ((f1)k->f)(r, A, n / k->u, V);
}
static int check(struct kern *k, long n) {
  int bad = 0;
  for (int c = 0; c < NCHK; c++) {
    fill(A, n); fill(B, n); fill(R0, n); V = rnd();
    if (c == 1) { memset(A, 0xff, n * 8); memset(B, 0xff, n * 8); memset(R0, 0xff, n * 8); V = ~0ull; }
    memcpy(R1, R0, n * 8); memcpy(R2, R0, n * 8);
    R1[n] = gmp(k->op, R1, n); R2[n] = run(k, R2, n);
    if (memcmp(R1, R2, (n + 1) * 8)) bad++;
  }
  return bad;
}
static double timeit(struct kern *k, long n) {
  fill(A, n); fill(B, n); fill(R2, n); V = rnd();
  long it = 1;
  for (;;) { double t0 = now(); for (long i = 0; i < it; i++) sink += k ? run(k, R2, n) : 0; double t = now() - t0;
    if (t > 2e6 || it > (1L << 30)) break; it *= 2; }
  double best = 1e30;
  for (int tr = 0; tr < TRIALS; tr++) { double t0 = now(); for (long i = 0; i < it; i++) sink += run(k, R2, n);
    double t = (now() - t0) / it; if (t < best) best = t; }
  return best;
}
static double timegmp(const char *op, long n) {
  fill(A, n); fill(B, n); fill(R1, n); V = rnd();
  long it = 1;
  for (;;) { double t0 = now(); for (long i = 0; i < it; i++) sink += gmp(op, R1, n); double t = now() - t0;
    if (t > 2e6 || it > (1L << 30)) break; it *= 2; }
  double best = 1e30;
  for (int tr = 0; tr < TRIALS; tr++) { double t0 = now(); for (long i = 0; i < it; i++) sink += gmp(op, R1, n);
    double t = (now() - t0) / it; if (t < best) best = t; }
  return best;
}
int main(void) {
  const char *ops[] = {"add_n", "sub_n", "addmul_1", "submul_1"};
  for (int o = 0; o < 4; o++)
    for (long n = 8; n <= 2048; n *= 4) {
      double tg = timegmp(ops[o], n);
      printf("%s\t%ld\t-\tgmp\t%.1f\t1.00\t0\n", ops[o], n, tg);
      for (unsigned i = 0; i < NK; i++) {
        if (strcmp(ks[i].op, ops[o]) || n % ks[i].u) continue;
        int bad = check(&ks[i], n); double t = timeit(&ks[i], n);
        printf("%s\t%ld\tu%d\t%s\t%.1f\t%.2f\t%d\n", ops[o], n, ks[i].u, ks[i].var, t, t / tg, bad);
      }
      fflush(stdout);
    }
  return 0;
}
