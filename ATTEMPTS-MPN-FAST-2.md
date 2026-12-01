# MPN-FAST-2 — failed and abandoned attempts

Paths are relative to `CatCrypt/Crypto/SecureCompilation/X86Backend/`.

## The language-server worker of a file whose import was not yet built (task 1, 10:09Z)

* **Failure.** `lean-query.py diag MpnMulAmBytesValue.lean` returned `fatalError` after
  `MpnMulAmTrip` (its import, so far checked only through the server) was built with
  `lake build`: the worker opened before the build stays failed.
* **Resolution.** `lean-query.py stop`, then the query again (0 diagnostics).

## The exporter term `amRowsObj = some amObj` by `kernel_rfl` (task 1, 10:16Z)

* **Attempt.** `MpnMulAmFront.amRowsObj = some MpnMulAmShipped.amObj := by kernel_rfl`
  (`wip/MPN-FAST-2/MpnMulAmExportTerm-probe.lean.txt`).
* **Failure.** Kernel declaration type mismatch: the kernel does not reduce the exporter, whose
  `canonicalizeMemrefThread` builds a `Std.HashMap String` (`String.hash` is opaque), as run 1
  found for the single loops.
* **Sizing.** The route of run 1's `*ExportTerm` modules applies: split the nested front at its
  two compiled bodies, the virtual body as a literal, the canonicalisation by rewriting (the
  fold lemma `arrChainAlias_eq_foldl`), and the rest of `lfundefPhysAbiOfVirt` evaluated by the
  kernel with the canonical body as an input. `MpnAddSubExportTerm.scalarAccOfCanon` is the
  copy for `toLfundefPhysAbiScalarAcc`; the nested program is exported by `toLfundefPhysAbi`, so
  a second copy (`physAbiOfCanon`) and the nested `ComL` split are new. Estimate 1–1.5 h.
  The theorem in the form of `mpn_mul_basecase_rt_correct` does not contain this conjunct (the
  plain-route `mulObj` has none either), so it is deferred behind the measurement.

## The exporter term, staged (task 1, 10:18Z–10:26Z) — done

* **Failure 1.** With only the `Init.Data.String.*` `import all` lines, every `kernel_rfl` of the
  module (even `isSome` of the front's count body) was rejected by the kernel ("declaration type
  mismatch"; the language server's `multi` reported the attempt as closed, since the kernel
  check comes at the declaration). **Resolution:** the full `import all` block of run 1's
  `*ExportTerm` modules (`Init.Data.Repr`, the list sort, `Init.Data.Array.Basic`, the string
  slices): the register names are built with `toString`.
* **Failure 2.** `simp` on the 80-instruction literal hit the maximum recursion depth (alias map
  and canonicalisation). **Resolution:** the alias map by `arrChainAlias_eq_foldl`, the literal
  split at its two stores (`amAliased_split`, kernel) with the rest store-free by a kernel check
  (`keepB`, `foldl_aliasStep_keep`); the canonicalisation through the map-free renaming
  `canonG`/`canonOpG` (`canonName_eq`, `canonOp_eq`) and a kernel evaluation (`amCanonG_eq`).

## Run 1 "Remaining" items 4 and 5 — sized, not attempted (10:40Z)

* **Item 4, linked bytes for the drivers (one program whose loop calls the leaf).** The basecase
  is now one front program with linked bytes (task 1). For the Karatsuba driver, the front
  would have to emit calls inside a loop with window pointers `rp + 8j` as arguments and a
  recursion; the call infrastructure (`CalleeSig.haltsC_linked_of_haltsO`, `ImageAddrCallOut`)
  is stated for the image relation of compiled programs, not for these drivers, and no front
  route here emits a call with a computed pointer argument. Estimate: a front extension plus a
  call-step proof per callee, well beyond the remaining budget.
* **Item 5, one u2 object for odd counts.** The u2 trip's count argument is the block count; an
  object for every `n` needs `n >> 1` and `n & 1` computed before two loops (the u2 trip, then a
  u1 tail trip). The loop routes take the trip count from an argument, and a straight-line
  prelude before a runtime loop is not one of the `FrontRoutePlan` shapes used by these kernels;
  a two-loop machine proof per kernel follows. Not attempted.
