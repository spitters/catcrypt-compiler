/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.MontStepsCIOS

/-!
# The Montgomery square block of the field route

`sqrBlkRouteS P` is the square block of a Montgomery record `P`: the square product
followed by the reduction, or the interleaved product of the operand with itself when the
complement `c = 2^(64n) - p` has few words. The interleaved form reduces by a subtraction
chain over the `cLen P` words of `c` and one double-word product for each word of `c` other
than `0` and `1`; the square product saves `n (n - 1) / 2` double-word products.

## Main definitions

* `cMulWords`: the number of words of `c` that need a product.
* `sqrInterleaveOk`: the condition of the interleaved form.
* `sqrBlkRouteS`: the square block.

## Main results

* `sqrBlkRouteS_denote`: on the Montgomery form of `x`, the block gives the encoding of
  `x * x`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Curve25519 (w64 MC nv)

variable {n : Nat} (P : LimbParams n)

/-- The number of words of the complement `cN P` other than `0` and `1`. -/
def cMulWords : Nat := ((digits (cLen P) (cN P)).filter fun d => decide (1 < d)).length

/-- The condition of the interleaved square: `p` is not `-1` modulo `2^64`, and the words
    of `2^(64n) - p` together with those of them that need a product are fewer than `n`. -/
def sqrInterleaveOk : Bool := !stepGOk P && decide (cLen P + cMulWords P < n)

variable {Γ : Ctxt jasminDialect}

/-- The square block of the field route: the interleaved product of `xs` with itself when
    `sqrInterleaveOk` holds, otherwise the square product followed by the reduction, in
    form G when `stepGOk` holds and with the plain steps when it does not. -/
def sqrBlkRouteS (xs : List (Var Γ w64)) : MC Γ (Rn n) :=
  if sqrInterleaveOk P then mulBlkIS P xs xs
  else if stepGOk P then sqrBlkS P xs
  else sqrBlk P xs

/-- On the Montgomery form of `x`, `sqrBlkRouteS` gives the encoding of `x * x`. -/
theorem sqrBlkRouteS_denote (W : Valuation Γ) (xs : List (Var Γ w64)) (hxs : xs.length = n)
    (x : ZMod P.p) (hx : nv W xs = (x * R P).val) :
    (sqrBlkRouteS P xs).denote W = enc P (x * x) := by
  unfold sqrBlkRouteS
  split
  · exact mulBlkIS_denote P W xs xs hxs hxs x x hx hx
  · split
    · exact sqrBlkS_denote P W xs hxs x hx
    · exact sqrBlk_denote P W xs hxs x hx

end CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont
