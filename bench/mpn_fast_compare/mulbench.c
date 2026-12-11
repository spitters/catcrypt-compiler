/* Unrolled-kernel bench: products from the verified front kernels against the runtime-count basecase
 * (mpn_mul_basecase_rt) and GMP 6.3.0. "rows-uK": GMP's basecase schedule rp[j+n] = addmul_1(rp + j, up, n, vp[j]) over
 * the front addmul_1 kernel of K limbs per trip (block count n/K; K | n). "kara-kC": the
 * Karatsuba recursion of MpnKaratsubaDenote.karaD (basecase for n <= max(C, 3), split m = n/2,
 * z1 - z0 - z2, recombination) in C glue over the rows basecase and the u1 add/sub kernels.
 * Method as fastbench.c (outputs compared with __gmpn_mul on NCHK random inputs; min over TRIALS of
 * a ~2 ms batch). Usage: mulbench table | mulbench cross LO HI STEP | mulbench karak N
 * | mulbench kara1p LO HI STEP */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t limb;
void __gmpn_mul_basecase(limb *, const limb *, long, const limb *, long);
limb __gmpn_mul(limb *, const limb *, long, const limb *, long);
void mpn_mul_basecase_rt(uint64_t *rp, uint64_t const *up, uint64_t const *vp, uint64_t un, uint64_t vn);
uint64_t mpn_add_n_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_addmul_1_u1_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u2_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
uint64_t mpn_addmul_1_u4_loop_owned(uint64_t *, uint64_t const *, uint64_t, uint64_t);
#define MAXN 4096
#define TRIALS 7
#define NCHK 10
static limb A[MAXN + 8], B[MAXN + 8], R1[2 * MAXN + 16], R2[2 * MAXN + 16];
static limb POOL[64 * MAXN]; static long pool_top;
static volatile limb sink;
static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void fill(limb *p, long n) { for (long i = 0; i < n; i++) p[i] = rnd(); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static limb *alloc(long n) { limb *p = POOL + pool_top; pool_top += n; return p; }
/* rows basecase, n x n -> 2n (rp zeroed here) */
static int rows_u = 2;
static void rows(limb *rp, const limb *up, const limb *vp, long n) {
  memset(rp, 0, 2 * n * sizeof(limb));
  for (long j = 0; j < n; j++) {
    if (rows_u == 4 && n % 4 == 0) rp[j + n] = mpn_addmul_1_u4_loop_owned(rp + j, up, n / 4, vp[j]);
    else if (rows_u >= 2 && n % 2 == 0) rp[j + n] = mpn_addmul_1_u2_loop_owned(rp + j, up, n / 2, vp[j]);
    else rp[j + n] = mpn_addmul_1_u1_loop_owned(rp + j, up, n, vp[j]);
  }
}
/* add with carry propagation: rp[0..rn) += ap[0..an), an <= rn (u1 add kernel + carry walk) */
static void add_into(limb *rp, long rn, const limb *ap, long an) {
  limb c = mpn_add_n_u1_loop_owned(rp, rp, ap, an);
  for (long i = an; c && i < rn; i++) { rp[i] += 1; c = (rp[i] == 0); }
}
static void sub_into(limb *rp, long rn, const limb *ap, long an) {
  limb bw = mpn_sub_n_u1_loop_owned(rp, rp, ap, an);
  for (long i = an; bw && i < rn; i++) { bw = (rp[i] == 0); rp[i] -= 1; }
}
static long kara_c = 32;
static void kara(limb *rp, const limb *a, const limb *b, long n) {
  long base = kara_c > 3 ? kara_c : 3;
  if (n <= base) { rows(rp, a, b, n); return; }
  long m = n / 2, h = n - m, save = pool_top;
  kara(rp, a, b, m);                    /* z0 -> rp[0, 2m)  */
  kara(rp + 2 * m, a + m, b + m, h);    /* z2 -> rp[2m, 2n) */
  limb *sa = alloc(h + 1), *sb = alloc(h + 1), *z1 = alloc(2 * h + 2);
  memset(sa, 0, (h + 1) * 8); memcpy(sa, a, m * 8); sa[h] = mpn_add_n_u1_loop_owned(sa, sa, a + m, h);
  memset(sb, 0, (h + 1) * 8); memcpy(sb, b, m * 8); sb[h] = mpn_add_n_u1_loop_owned(sb, sb, b + m, h);
  kara(z1, sa, sb, h + 1);              /* (a0 + a1)(b0 + b1), 2h + 2 limbs */
  sub_into(z1, 2 * h + 2, rp, 2 * m);
  sub_into(z1, 2 * h + 2, rp + 2 * m, 2 * h);
  add_into(rp + m, 2 * n - m, z1, 2 * h + 2 <= 2 * n - m ? 2 * h + 2 : 2 * n - m);
  pool_top = save;
}
/* "kara1p": the schedule of MpnKaratsubaDrive.KaraRun1 as proved (n = 2m, m >= 2): the u1 add_n
 * half sums with the carries stored, three row products over the u1 addmul_1 into zero buffers,
 * two in-place u1 sub_n on 2m + 2 limbs (zero tails as paddings), one in-place u1 add_n on 3m
 * limbs. The zeroing of R (4m + 2 words) and Z1 (3m + 2 words) is timed with it. */
static limb KSA[MAXN + 8], KSB[MAXN + 8], KZ1[3 * MAXN + 8];
static void rows1z(limb *rp, const limb *up, const limb *vp, long n) {
  for (long j = 0; j < n; j++) rp[j + n] = mpn_addmul_1_u1_loop_owned(rp + j, up, n, vp[j]);
}
static void kara1p(limb *R, const limb *a, const limb *b, long n) {
  long m = n / 2;
  memset(R, 0, (4 * m + 2) * 8); memset(KZ1, 0, (3 * m + 2) * 8);
  KSA[m] = mpn_add_n_u1_loop_owned(KSA, a, a + m, m);
  KSB[m] = mpn_add_n_u1_loop_owned(KSB, b, b + m, m);
  rows1z(KZ1, KSA, KSB, m + 1);
  rows1z(R, a, b, m);
  mpn_sub_n_u1_loop_owned(KZ1, KZ1, R, 2 * m + 2);
  rows1z(R + 2 * m, a + m, b + m, m);
  mpn_sub_n_u1_loop_owned(KZ1, KZ1, R + 2 * m, 2 * m + 2);
  mpn_add_n_u1_loop_owned(R + m, R + m, KZ1, 3 * m);
}
enum { GMPB, GMPM, CHAIN, ROWS, KARA, KARA1P };
static const char *nm[] = {"gmp_basecase", "gmp_mul", "chain_basecase", "rows", "kara", "kara1p"};
static void call(int o, long n) {
  switch (o) {
  case GMPB: __gmpn_mul_basecase(R1, A, n, B, n); break;
  case GMPM: __gmpn_mul(R1, A, n, B, n); break;
  case CHAIN: memset(R2, 0, (2 * n + 1) * 8); mpn_mul_basecase_rt(R2, A, B, n, n); break;
  case ROWS: rows(R2, A, B, n); break;
  case KARA: pool_top = 0; kara(R2, A, B, n); break;
  case KARA1P: kara1p(R2, A, B, n); break;
  }
}
static int check(int o, long n) {
  int bad = 0;
  for (int c = 0; c < NCHK; c++) {
    fill(A, n); fill(B, n);
    if (c == 1) { memset(A, 0xff, n * 8); memset(B, 0xff, n * 8); }
    __gmpn_mul(R1, A, n, B, n); call(o, n);
    if (o >= CHAIN && memcmp(R1, R2, 2 * n * 8)) bad++;
  }
  return bad;
}
static double timeit(int o, long n) {
  fill(A, n); fill(B, n);
  long it = 1;
  for (;;) { double t0 = now(); for (long i = 0; i < it; i++) call(o, n); double t = now() - t0;
    if (t > 2e6 || it > (1L << 30)) break; it *= 2; }
  double best = 1e30;
  for (int tr = 0; tr < TRIALS; tr++) { double t0 = now(); for (long i = 0; i < it; i++) call(o, n);
    double t = (now() - t0) / it; if (t < best) best = t; }
  sink += R1[0] + R2[0];
  return best;
}
int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "table")) {
    long ks = argc >= 3 ? atol(argv[2]) : 32;
    for (long n = 4; n <= 2048; n *= 2) {
      double tg = timeit(GMPB, n), tm = timeit(GMPM, n);
      printf("mul\t%ld\tgmp_basecase\t%.1f\t1.00\t0\n", n, tg);
      printf("mul\t%ld\tgmp_mul\t%.1f\t%.2f\t0\n", n, tm, tm / tg);
      int bad = check(CHAIN, n); double t = timeit(CHAIN, n);
      printf("mul\t%ld\tchain_basecase\t%.1f\t%.2f\t%d\n", n, t, t / tg, bad);
      for (int u = 1; u <= 4; u *= 2) { rows_u = u; bad = check(ROWS, n); t = timeit(ROWS, n);
        printf("mul\t%ld\trows-u%d\t%.1f\t%.2f\t%d\n", n, u, t, t / tg, bad); }
      rows_u = 4; kara_c = ks; bad = check(KARA, n); t = timeit(KARA, n);
      printf("mul\t%ld\tkara-k%ld\t%.1f\t%.2f\t%d\n", n, ks, t, t / tg, bad);
      fflush(stdout);
    }
    return 0;
  }
  if (argc >= 5 && !strcmp(argv[1], "cross")) {
    long lo = atol(argv[2]), hi = atol(argv[3]), st = atol(argv[4]);
    rows_u = 4;
    for (long n = lo; n <= hi; n += st) {
      double tb = timeit(ROWS, n);
      kara_c = (n + 1) / 2 + 1; int bad = check(KARA, n); double t1 = timeit(KARA, n);
      printf("cross\t%ld\trows-u4\t%.1f\tkara-1level\t%.1f\t%.3f\t%d\n", n, tb, t1, t1 / tb, bad);
      fflush(stdout);
    }
    return 0;
  }
  if (argc >= 5 && !strcmp(argv[1], "kara1p")) {
    long lo = atol(argv[2]), hi = atol(argv[3]), st = atol(argv[4]);
    for (long n = lo; n <= hi; n += st) {
      if (n % 2 || n < 4) continue;
      double tg = timeit(GMPB, n), tm = timeit(GMPM, n);
      rows_u = 1; int b1 = check(ROWS, n); double tr = timeit(ROWS, n);
      int b2 = check(KARA1P, n); double tk = timeit(KARA1P, n);
      printf("kara1p\t%ld\tgmp_basecase\t%.1f\tgmp_mul\t%.1f\trows-u1\t%.1f\t%d\tkara1p\t%.1f\t%d\t%.3f\n",
        n, tg, tm, tr, b1, tk, b2, tk / tr); fflush(stdout); }
    return 0;
  }
  if (argc >= 3 && !strcmp(argv[1], "karak")) {
    long n = atol(argv[2]); rows_u = 4;
    for (long k = 8; k <= n; k *= 2) { kara_c = k; int bad = check(KARA, n); double t = timeit(KARA, n);
      printf("karak\t%ld\tk=%ld\t%.1f\t%d\n", n, k, t, bad); fflush(stdout); }
    return 0;
  }
  fprintf(stderr, "usage\n"); return 2;
}
