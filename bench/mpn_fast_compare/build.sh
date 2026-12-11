#!/usr/bin/env bash
# Unrolled-kernel bench: emit the front kernels' objects and build the four harnesses (clang-18 -O2)
# against libgmp.a of the Lean v4.36.0 release and the loop-kernel objects of crates/catcrypt-mpn/obj.
# Usage (repository root): bash bench/mpn_fast_compare/build.sh [LEAN_PREFIX]
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
L=${1:-$(PATH=$HOME/.elan/bin:$PATH lean --print-prefix)}
D=bench/mpn_fast_compare
PATH=$HOME/.elan/bin:$PATH lake env lean $D/emit.lean
sha256sum $D/obj/*.o
C=crates/catcrypt-mpn/obj
G=$L/lib/libgmp.a
clang-18 -O2 -o $D/fastbench $D/fastbench.c $D/obj/mpn_add_n_u{1,2,4}_loop_owned.o \
  $D/obj/mpn_sub_n_u{1,2,4}_loop_owned.o $C/mpn_add_n_loop_owned.o $C/mpn_sub_n_loop_owned.o $G
clang-18 -O2 -o $D/ambench $D/ambench.c $D/obj/mpn_addmul_1_u{1,2,4}_loop_owned.o $G
clang-18 -O2 -o $D/smbench $D/smbench.c $D/obj/mpn_submul_1_u{1,2,4}_loop_owned.o $G
clang-18 -O2 -o $D/mulbench $D/mulbench.c $D/obj/mpn_add_n_u1_loop_owned.o \
  $D/obj/mpn_sub_n_u1_loop_owned.o $D/obj/mpn_addmul_1_u{1,2,4}_loop_owned.o \
  $C/mpn_mul_basecase_rt_owned.o $G
echo "built $D/{fastbench,ambench,smbench,mulbench}"
