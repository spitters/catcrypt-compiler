/* Unrolled-kernel bench: the unrolled front kernels (add_n/sub_n at unroll factor u, block-count ABI:
 * the count argument is n/u) against the loop kernels of crates/catcrypt-mpn (objects in
 * crates/catcrypt-mpn/obj) and GMP 6.3.0 (libgmp.a of the Lean v4.36.0 release). Method: outputs
 * compared with GMP's on NCHK random inputs (fixed seed) including an all-ones carry case, then the
 * minimum over TRIALS of the per-call time of a ~2 ms batch.
 * Usage: fastbench addsub            n = 1, 2, 4, ..., 2048 (u-kernels where u | n)
 * Output TSV: op n kernel ns ratio_to_gmp mismatches */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef uint64_t limb;
limb __gmpn_add_n(limb *, const limb *, const limb *, long);
limb __gmpn_sub_n(limb *, const limb *, const limb *, long);
uint64_t mpn_add_n_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
uint64_t mpn_sub_n_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
#define K(op, u) uint64_t mpn_##op##_n_u##u##_loop_owned(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
K(add,1) K(add,2) K(add,4) K(sub,1) K(sub,2) K(sub,4)
typedef uint64_t (*kfn)(uint64_t *, uint64_t const *, uint64_t const *, uint64_t);
#define MAXN 4096
#define TRIALS 7
#define NCHK 20
static limb A[MAXN + 8], B[MAXN + 8], R1[2 * MAXN + 8], R2[2 * MAXN + 8];
static volatile limb sink;
static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void fill(limb *p, long n) { for (long i = 0; i < n; i++) p[i] = rnd(); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
struct kern { const char *name; int sub; int u; kfn f; };
static struct kern ks[] = {
  {"chain", 0, 1, mpn_add_n_loop_owned}, {"u1", 0, 1, mpn_add_n_u1_loop_owned},
  {"u2", 0, 2, mpn_add_n_u2_loop_owned}, {"u4", 0, 4, mpn_add_n_u4_loop_owned},
  {"chain", 1, 1, mpn_sub_n_loop_owned}, {"u1", 1, 1, mpn_sub_n_u1_loop_owned},
  {"u2", 1, 2, mpn_sub_n_u2_loop_owned}, {"u4", 1, 4, mpn_sub_n_u4_loop_owned} };
#define NK (sizeof ks / sizeof ks[0])
static void gcall(int sub, long n) { R1[n] = sub ? __gmpn_sub_n(R1, A, B, n) : __gmpn_add_n(R1, A, B, n); }
static void kcall(struct kern *k, long n) { R2[n] = k->f(R2, A, B, (uint64_t)(n / k->u)); }
static int check(struct kern *k, long n) {
  int bad = 0;
  for (int c = 0; c < NCHK; c++) {
    fill(A, n); fill(B, n);
    if (c == 1) { memset(A, 0xff, n * sizeof(limb)); B[0] |= 1; }
    if (c == 2) { memset(A, 0, n * sizeof(limb)); B[0] |= 1; }
    gcall(k->sub, n); kcall(k, n);
    if (memcmp(R1, R2, (n + 1) * sizeof(limb))) bad++;
  }
  return bad;
}
#define TIME(stmt, out) do { fill(A, n); fill(B, n); long it = 1; \
  for (;;) { double t0 = now(); for (long i = 0; i < it; i++) { stmt; } double t = now() - t0; \
    if (t > 2e6 || it > (1L << 30)) break; it *= 2; } \
  double best = 1e30; for (int tr = 0; tr < TRIALS; tr++) { double t0 = now(); \
    for (long i = 0; i < it; i++) { stmt; } double t = (now() - t0) / it; if (t < best) best = t; } \
  sink += R1[0] + R2[0]; out = best; } while (0)
int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "addsub")) {
    for (long n = 1; n <= 2048; n *= 2)
      for (int sub = 0; sub <= 1; sub++) {
        double tg; TIME(gcall(sub, n), tg);
        printf("%s\t%ld\tgmp\t%.1f\t1.00\t0\n", sub ? "sub_n" : "add_n", n, tg);
        for (unsigned j = 0; j < NK; j++) {
          struct kern *k = &ks[j];
          if (k->sub != sub || n % k->u) continue;
          int bad = check(k, n); double tk; TIME(kcall(k, n), tk);
          printf("%s\t%ld\t%s\t%.1f\t%.2f\t%d\n", sub ? "sub_n" : "add_n", n, k->name, tk, tk / tg, bad);
        }
        fflush(stdout);
      }
    return 0;
  }
  fprintf(stderr, "usage: fastbench addsub\n"); return 2;
}
