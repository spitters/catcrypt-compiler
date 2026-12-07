/* Basecase bench: the basecase over the one-limb addmul_1 position as one front program
 * (mpn_mul_basecase_am, the object of mpn_mul_basecase_am_correct) against GMP 6.3.0
 * mpn_mul_basecase, the MPN-CHAIN basecase (mpn_mul_basecase_rt) and the row driver over the
 * u1/u2/u4 addmul_1 kernels of run 1 (C glue). Method as MPN-BENCH: outputs compared with
 * __gmpn_mul on NCHK inputs (random, all ones), min over TRIALS of a ~2 ms batch.
 * Usage: ambasebench square | ambasebench rect */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t limb;
void __gmpn_mul_basecase(limb *, const limb *, long, const limb *, long);
limb __gmpn_mul(limb *, const limb *, long, const limb *, long);
void mpn_mul_basecase_rt(uint64_t *rp, uint64_t const *up, uint64_t const *vp, uint64_t un, uint64_t vn);
void mpn_mul_basecase_am(uint64_t *rp, uint64_t const *up, uint64_t const *vp, uint64_t un, uint64_t vn);
uint64_t mpn_addmul_1_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u2_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u4_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
#define MAXN 4096
#define TRIALS 7
#define NCHK 10
static limb A[MAXN + 8], B[MAXN + 8], R1[2 * MAXN + 16], R2[2 * MAXN + 16];
static volatile limb sink;
static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void fill(limb *p, long n) { for (long i = 0; i < n; i++) p[i] = rnd(); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int rows_u = 1;
static void rows(limb *rp, const limb *up, long un, const limb *vp, long vn) {
  memset(rp, 0, (un + vn) * sizeof(limb));
  for (long j = 0; j < vn; j++) {
    if (rows_u == 4 && un % 4 == 0) rp[j + un] = mpn_addmul_1_u4_loop_owned(rp + j, up, un / 4, vp[j]);
    else if (rows_u == 2 && un % 2 == 0) rp[j + un] = mpn_addmul_1_u2_loop_owned(rp + j, up, un / 2, vp[j]);
    else rp[j + un] = mpn_addmul_1_u1_loop_owned(rp + j, up, un, vp[j]);
  }
}
enum { GMPB, CHAIN, AM, ROWS };
static void call(int o, long un, long vn) {
  switch (o) {
  case GMPB: __gmpn_mul_basecase(R1, A, un, B, vn); break;
  case CHAIN: memset(R2, 0, (un + vn + 1) * 8); mpn_mul_basecase_rt(R2, A, B, un, vn); break;
  case AM: memset(R2, 0, (un + vn + 1) * 8); mpn_mul_basecase_am(R2, A, B, un, vn); break;
  case ROWS: rows(R2, A, un, B, vn); break;
  }
}
static int check(int o, long un, long vn) {
  int bad = 0;
  for (int c = 0; c < NCHK; c++) {
    fill(A, un); fill(B, vn);
    if (c == 1) { memset(A, 0xff, un * 8); memset(B, 0xff, vn * 8); }
    if (un >= vn) __gmpn_mul(R1, A, un, B, vn); else __gmpn_mul(R1, B, vn, A, un);
    call(o, un, vn);
    if (memcmp(R1, R2, (un + vn) * 8)) bad++;
    if ((o == CHAIN || o == AM) && R2[un + vn] != 0) bad++;
  }
  return bad;
}
static double timeit(int o, long un, long vn) {
  fill(A, un); fill(B, vn);
  long it = 1;
  for (;;) { double t0 = now(); for (long i = 0; i < it; i++) call(o, un, vn); double t = now() - t0;
    if (t > 2e6 || it > (1L << 30)) break; it *= 2; }
  double best = 1e30;
  for (int tr = 0; tr < TRIALS; tr++) { double t0 = now(); for (long i = 0; i < it; i++) call(o, un, vn);
    double t = (now() - t0) / it; if (t < best) best = t; }
  sink += R1[0] + R2[0];
  return best;
}
static void row(long un, long vn) {
  double tg = timeit(GMPB, un, vn);
  printf("mul\t%ld\t%ld\tgmp_basecase\t%.1f\t1.00\t0\n", un, vn, tg);
  int bad = check(CHAIN, un, vn); double t = timeit(CHAIN, un, vn);
  printf("mul\t%ld\t%ld\tchain_basecase\t%.1f\t%.2f\t%d\n", un, vn, t, t / tg, bad);
  bad = check(AM, un, vn); t = timeit(AM, un, vn);
  printf("mul\t%ld\t%ld\tam_basecase\t%.1f\t%.2f\t%d\n", un, vn, t, t / tg, bad);
  for (int u = 1; u <= 4; u *= 2) { rows_u = u; bad = check(ROWS, un, vn); t = timeit(ROWS, un, vn);
    printf("mul\t%ld\t%ld\trows-u%d\t%.1f\t%.2f\t%d\n", un, vn, u, t, t / tg, bad); }
  fflush(stdout);
}
int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "square")) {
    for (long n = 1; n <= 2048; n *= 2) row(n, n);
    return 0;
  }
  if (argc >= 2 && !strcmp(argv[1], "rect")) {
    long sz[][2] = {{3, 1}, {7, 5}, {13, 2}, {33, 17}, {100, 3}, {257, 129}, {1000, 31}};
    for (unsigned i = 0; i < sizeof sz / sizeof sz[0]; i++) row(sz[i][0], sz[i][1]);
    return 0;
  }
  fprintf(stderr, "usage: ambasebench square | rect\n");
  return 2;
}
