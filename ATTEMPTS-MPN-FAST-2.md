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
