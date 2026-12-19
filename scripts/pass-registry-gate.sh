#!/usr/bin/env bash
# File-level check of the pass registry PASSES.tsv, without Lean.
#
# Fails when a module whose name marks it as a pass module has no row, when a row names a module
# that has no source file, or when PASSES.md is not the file scripts/gen-passes-md.py generates.
# The name predicate mirrors isPassModule of CatCrypt/Crypto/Optimizer/PassReach.lean; that
# predicate, run by `lake exe pass-reach` over the import closure of the routes, is the authority,
# and this check covers every module file, including those outside that closure.
set -euo pipefail
cd "$(dirname "$0")/.."

mods=$(git ls-files -co --exclude-standard -- 'CatCrypt/*.lean' | sed 's/\.lean$//; s#/#.#g' | sort -u)

pass=$(printf '%s\n' "$mods" | awk '
BEGIN {
  nw = split("Inline CSE CopyProp Spill RegAlloc Coalesce Sched Select Fuse Elim Pass Unroll Hoist LICM Vectoriz Peephole Reload Remat Optimi DCE DeadCode ConstFold StrengthReduce Forward Uncompute Mem2Reg Rewrite Canonical Strengthen Isel InstrSelect Reschedule Legaliz Fold Narrow Montify Egraph Saturat Pipeline OptBlocks CryptOpt", W, " ")
  ns = split("CatCrypt.Crypto.Optimizer CatCrypt.Crypto.SecureCompilation CatCrypt.Crypto.Hax CatCrypt.Crypto.Jasmin CatCrypt.Hax", P, " ")
  nx = split("Test Tests Probe Census Bench Main Draft Skeleton Kat KAT Demo Reach", X, " ")
}
function endsw(s, t) { return length(s) >= length(t) && substr(s, length(s) - length(t) + 1) == t }
{
  m = $0; inscope = 0
  for (i = 1; i <= ns; i++) if (m == P[i] || index(m, P[i] ".") == 1) inscope = 1
  if (!inscope) next
  n = split(m, C, ".")
  for (i = 1; i <= n; i++) if (C[i] == "Demos") next
  for (i = 1; i <= nx; i++) if (endsw(C[n], X[i])) next
  ok = 0
  for (i = 1; i <= n; i++) if (C[i] == "Optimizer") ok = 1
  for (i = 2; i <= n && !ok; i++) {
    if (endsw(C[i], "Opt")) ok = 1
    for (j = 1; j <= nw && !ok; j++) if (index(C[i], W[j]) > 0) ok = 1
  }
  if (ok) print m
}')

rows=$(awk -F'\t' 'NR > 1 { print $1 }' PASSES.tsv | sort)
rc=0
missing=$(comm -23 <(printf '%s\n' "$pass" | sort) <(printf '%s\n' "$rows"))
if [ -n "$missing" ]; then
  echo "pass-registry: pass modules without a row in PASSES.tsv:"; printf '  %s\n' $missing; rc=1
fi
stale=$(comm -13 <(printf '%s\n' "$mods") <(printf '%s\n' "$rows"))
if [ -n "$stale" ]; then
  echo "pass-registry: rows of PASSES.tsv without a module file:"; printf '  %s\n' $stale; rc=1
fi
bad=$(awk -F'\t' 'NR > 1 && $3 !~ /^(on-route\([A-Za-z]+(\+[A-Za-z]+)*\)|superseded-by\(CatCrypt\.[A-Za-z0-9_.]+\)|part-of\(CatCrypt\.[A-Za-z0-9_.]+\)|kernel-producer|research|rejected\(.+\))$/ { print $1 " " $3 }' PASSES.tsv)
if [ -n "$bad" ]; then
  echo "pass-registry: rows with a malformed status:"; printf '%s\n' "$bad" | sed 's/^/  /'; rc=1
fi
python3 scripts/gen-passes-md.py --check || rc=1
[ "$rc" = 0 ] && echo "pass-registry: $(printf '%s\n' "$rows" | wc -l) rows, every pass module registered"
exit "$rc"
