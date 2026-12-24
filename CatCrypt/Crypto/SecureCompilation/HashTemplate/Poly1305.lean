/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.StraightLine

/-!
# The Poly1305 block step as a constant-time `jasminDialect` template

One step of Poly1305 (RFC 8439, section 2.5) on 64-bit words as a straight-line program of
`jasminDialect` generated through the compiler of `HashTemplate.StraightLine`. The program reads
ten words from one stack array: the accumulator `h0 h1 h2`, the key half `r0 r1`, the message
block `m0 m1` with its pad word, and the key half `s0 s1`. It stores five words into the output
array: the new accumulator, reduced modulo `2 ^ 130 - 5`, and the tag of the message that ends
at this block. The program clamps `r`, and reads the accumulator modulo `2 ^ 130` and the pad
word modulo `2`, so its value is `polyStep` at every input (`HashTemplate.Poly1305Value`).

The product is computed on limbs of 26 bits with the wrapped multiples `5 r_i`. No sum exceeds
`2 ^ 64`, so the program has no carry flag, no comparison and no branch.

## Main definitions

* `WExp.varsLt`, `letsBelow`: the expressions of a let-list read only words bound before them.
* `polyP`, `polyStep`: the prime and the reference step on words.
* `polyLets`, `polyInCtxt`, `polyBlockBody`: the let-list, the input context and the program.

## Main results

* `evalLets_get`: every word of a let-list satisfies the equation of its expression.
* `polyBlockBody_events`: the program emits the same events at every two valuations, at
  leakage parameters with no variable-time operation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Algebraic.ModArithLimbTemplate (LeakFixed)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)
open Ctxt (Var Valuation)

/-! ## 1. The equations of a let-list -/

/-- The expression reads only words numbered below `n`. -/
def WExp.varsLt {w : Nat} (n : Nat) : WExp w → Bool
  | .var i => decide (i < n)
  | .const _ => true
  | .bin _ a b => a.varsLt n && b.varsLt n
  | .rotr _ a => a.varsLt n
  | .shr _ a => a.varsLt n

/-- The expression at position `j` of the list reads only words numbered below `n + j`. -/
def letsBelow {w : Nat} : Nat → List (WExp w) → Bool
  | _, [] => true
  | n, e :: es => e.varsLt n && letsBelow (n + 1) es

/-- An expression that reads words below `n` has the same value at environments that agree
    there. -/
theorem WExp.eval_congr {w n : Nat} {ρ ρ' : Nat → BitVec w} (h : ∀ i < n, ρ i = ρ' i)
    (e : WExp w) (he : e.varsLt n = true) : e.eval ρ = e.eval ρ' := by
  induction e with
  | var i => exact h i (by simpa [WExp.varsLt] using he)
  | const x => rfl
  | bin op a b iha ihb =>
      simp only [WExp.varsLt, Bool.and_eq_true] at he
      simp only [WExp.eval, iha he.1, ihb he.2]
  | rotr k a ih => simp only [WExp.eval, ih he]
  | shr k a ih => simp only [WExp.eval, ih he]

/-- **Every word of a let-list satisfies the equation of its expression** at the final values,
    when each expression reads only words bound before it. -/
theorem evalLets_get {w : Nat} (es : List (WExp w)) (ρ : Nat → BitVec w) (n : Nat)
    (h : letsBelow n es = true) (j : Nat) (e : WExp w) (hj : es[j]? = some e) :
    evalLets ρ n es (n + j) = e.eval (evalLets ρ n es) := by
  induction es generalizing ρ n j with
  | nil => simp at hj
  | cons e' es ih =>
      simp only [letsBelow, Bool.and_eq_true] at h
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          simp only [evalLets, Nat.add_zero]
          rw [evalLets_of_lt _ _ _ _ (Nat.lt_succ_self n)]
          simp only [ite_true]
          refine WExp.eval_congr (n := n) (fun i hi => ?_) e' h.1
          rw [evalLets_of_lt _ _ _ _ (Nat.lt_succ_of_lt hi)]
          simp [Nat.ne_of_lt hi]
      | succ j =>
          simp only [List.getElem?_cons_succ] at hj
          have := ih (fun i => if i = n then e'.eval ρ else ρ i) (n + 1) h.2 j hj
          rw [show n + 1 + j = n + (j + 1) by omega] at this
          exact this

/-! ## 2. The reference step on words -/

/-- The prime `2 ^ 130 - 5` of Poly1305. -/
def polyP : Nat := 2 ^ 130 - 5

/-- The clamp mask of the low word of `r`. -/
def polyClamp0 : BitVec 64 := 0x0ffffffc0fffffff

/-- The clamp mask of the high word of `r`. -/
def polyClamp1 : BitVec 64 := 0x0ffffffc0ffffffc

/-- The accumulator of the ten input words: the words `0, 1, 2`, modulo `2 ^ 130`. -/
def polyAcc (S : Fin 10 → BitVec 64) : Nat :=
  (S 0).toNat + 2 ^ 64 * (S 1).toNat + 2 ^ 128 * ((S 2).toNat % 4)

/-- The clamped key half `r` of the ten input words: the words `3, 4`. -/
def polyR (S : Fin 10 → BitVec 64) : Nat :=
  (S 3 &&& polyClamp0).toNat + 2 ^ 64 * (S 4 &&& polyClamp1).toNat

/-- The message block of the ten input words: the words `5, 6` and the pad bit in word `7`. -/
def polyMsg (S : Fin 10 → BitVec 64) : Nat :=
  (S 5).toNat + 2 ^ 64 * (S 6).toNat + 2 ^ 128 * ((S 7).toNat % 2)

/-- The key half `s` of the ten input words: the words `8, 9`. -/
def polyS (S : Fin 10 → BitVec 64) : Nat :=
  (S 8).toNat + 2 ^ 64 * (S 9).toNat

/-- The new accumulator `(acc + m) r mod (2 ^ 130 - 5)`. -/
def polyNext (S : Fin 10 → BitVec 64) : Nat :=
  (polyAcc S + polyMsg S) * polyR S % polyP

/-- The five output words of an accumulator `N` and the key half `s`: the three words of `N`
    and the two words of the tag `(N + s) mod 2 ^ 128`. -/
def polyOut (N s : Nat) : Fin 5 → BitVec 64 :=
  ![BitVec.ofNat 64 N, BitVec.ofNat 64 (N / 2 ^ 64), BitVec.ofNat 64 (N / 2 ^ 128),
    BitVec.ofNat 64 ((N + s) % 2 ^ 128), BitVec.ofNat 64 ((N + s) % 2 ^ 128 / 2 ^ 64)]

/-- **The reference step of Poly1305 on words**: the new accumulator and the tag. -/
def polyStep (S : Fin 10 → BitVec 64) : Fin 5 → BitVec 64 :=
  polyOut (polyNext S) (polyS S)

/-! ## 3. The symbolic step -/

namespace Poly1305Lets

/-- The sum of two expressions. -/
abbrev ad (a b : WExp 64) : WExp 64 := .bin .add a b
/-- The product of two expressions. -/
abbrev ml (a b : WExp 64) : WExp 64 := .bin .mul a b
/-- The shift to the left by a constant. -/
abbrev sl (a : WExp 64) (k : Nat) : WExp 64 := .bin .shl a (.const (BitVec.ofNat 64 k))
/-- The low 26 bits. -/
abbrev lo (a : WExp 64) : WExp 64 := .bin .and a (.const 0x3ffffff)
/-- The low 32 bits. -/
abbrev lo32 (a : WExp 64) : WExp 64 := .bin .and a (.const 0xffffffff)
/-- The word numbered `i`. -/
abbrev x (i : Nat) : WExp 64 := .var i

/-- The limb `i` of 26 bits of the number with the words numbered `a`, `b` and the top word
    `c`. -/
def limb (a b : Nat) (c : WExp 64) : Nat → WExp 64
  | 0 => lo (x a)
  | 1 => lo (.shr 26 (x a))
  | 2 => lo (ad (.shr 52 (x a)) (sl (x b) 12))
  | 3 => lo (.shr 14 (x b))
  | _ => ad (.shr 40 (x b)) (sl c 24)

/-- The sum of five products of words. -/
def dot (p q r s t : Nat × Nat) : WExp 64 :=
  ad (ad (ad (ad (ml (x p.1) (x p.2)) (ml (x q.1) (x q.2))) (ml (x r.1) (x r.2)))
    (ml (x s.1) (x s.2))) (ml (x t.1) (x t.2))

/-- The top word of the accumulator, modulo `4`. -/
abbrev topA : WExp 64 := .bin .and (x 2) (.const 3)
/-- The pad word, modulo `2`. -/
abbrev topM : WExp 64 := .bin .and (x 7) (.const 1)

end Poly1305Lets

open Poly1305Lets in
/-- **The let-list of the step** over the input words numbered `0, …, 9`; the first binding is
    the word `10`. Words `10-11`: the clamped `r`. `12-16`: its limbs. `17-20`: the wrapped
    multiples. `21-25`: the limbs of `acc + m`. `26-30`: the product. `31-36`: the carries.
    `37`: the quotient by the prime. `38-42`: the reduced limbs. `43-45`: the accumulator.
    `46-49`: the tag. -/
def polyLets : List (WExp 64) :=
  [ .bin .and (x 3) (.const polyClamp0),
    .bin .and (x 4) (.const polyClamp1),
    limb 10 11 (.const 0) 0, limb 10 11 (.const 0) 1, limb 10 11 (.const 0) 2,
    limb 10 11 (.const 0) 3, limb 10 11 (.const 0) 4,
    ml (x 13) (.const 5), ml (x 14) (.const 5), ml (x 15) (.const 5), ml (x 16) (.const 5),
    ad (limb 0 1 topA 0) (limb 5 6 topM 0),
    ad (limb 0 1 topA 1) (limb 5 6 topM 1),
    ad (limb 0 1 topA 2) (limb 5 6 topM 2),
    ad (limb 0 1 topA 3) (limb 5 6 topM 3),
    ad (limb 0 1 topA 4) (limb 5 6 topM 4),
    dot (21, 12) (22, 20) (23, 19) (24, 18) (25, 17),
    dot (21, 13) (22, 12) (23, 20) (24, 19) (25, 18),
    dot (21, 14) (22, 13) (23, 12) (24, 20) (25, 19),
    dot (21, 15) (22, 14) (23, 13) (24, 12) (25, 20),
    dot (21, 16) (22, 15) (23, 14) (24, 13) (25, 12),
    ad (x 27) (.shr 26 (x 26)),
    ad (x 28) (.shr 26 (x 31)),
    ad (x 29) (.shr 26 (x 32)),
    ad (x 30) (.shr 26 (x 33)),
    ad (lo (x 26)) (ml (.shr 26 (x 34)) (.const 5)),
    ad (lo (x 31)) (.shr 26 (x 35)),
    .shr 26 (ad (lo (x 34)) (.shr 26 (ad (lo (x 33)) (.shr 26 (ad (lo (x 32))
      (.shr 26 (ad (x 36) (.shr 26 (ad (lo (x 35)) (.const 5)))))))))),
    ad (lo (x 35)) (ml (x 37) (.const 5)),
    ad (x 36) (.shr 26 (x 38)),
    ad (lo (x 32)) (.shr 26 (x 39)),
    ad (lo (x 33)) (.shr 26 (x 40)),
    ad (lo (x 34)) (.shr 26 (x 41)),
    ad (ad (lo (x 38)) (sl (lo (x 39)) 26)) (sl (x 40) 52),
    ad (ad (.shr 12 (lo (x 40))) (sl (lo (x 41)) 14)) (sl (x 42) 40),
    .shr 24 (lo (x 42)),
    ad (lo32 (x 43)) (lo32 (x 8)),
    ad (ad (.shr 32 (x 43)) (.shr 32 (x 8))) (.shr 32 (x 46)),
    ad (x 43) (x 8),
    ad (ad (x 44) (x 9)) (.shr 32 (x 47)) ]

/-- The store list of the step: the accumulator, then the tag. -/
def polyStores : List (Nat × Nat) := [(0, 43), (1, 44), (2, 45), (3, 48), (4, 49)]

/-! ## 4. The program -/

/-- The input context of the step: the input array of ten words and the output array of five
    words. -/
abbrev polyInCtxt : Ctxt jasminDialect := [.stackArr 64 10, .stackArr 64 5]

/-- **The Poly1305 step as a `jasminDialect` program**: the loads of the ten words of the input
    array as the words numbered `0, …, 9`, the compiled let-list `polyLets` from the word
    numbered `10`, and the stores of the five output words at register indices. -/
def polyBlockBody : Com jasminDialect polyInCtxt (.stackArr 64 5) :=
  genLoad Var.here 0 fun ρ0 v0 =>
  genLoads (List.range' 1 9) (ρ0 _ .here) 1 (fun _ => v0) fun ρ1 env1 =>
  genLetsR polyLets 10 env1 fun ρ2 env2 =>
  genStoresIdx polyStores (ρ2 _ (ρ1 _ (ρ0 _ (.there .here)))) env2

/-- **The events of the Poly1305 step are fixed**: at leakage parameters with no variable-time
    operation, the program emits the same events at every two valuations. -/
theorem polyBlockBody_events (Pj : JLeakParams) (hV : ∀ op, Pj.opVT op = none) :
    LeakFixed (jLeakModel Pj) polyBlockBody := by
  unfold polyBlockBody
  exact genLoad_fixed Pj hV _ _ _ fun _ _ => genLoads_fixed Pj hV _ _ _ _ _ fun _ _ =>
    genLetsR_fixed Pj hV _ _ _ _ fun _ _ => genStoresIdx_fixed Pj hV _ _ _

/-- The value of the program from the values of its let-list: the output array holds the words
    `43, 44, 45, 48, 49`. -/
theorem polyBlockBody_lets (S : Fin 10 → BitVec 64) (O : Fin 5 → BitVec 64) :
    ∃ ρ : Nat → BitVec 64, (∀ i (h : i < 10), ρ i = S ⟨i, h⟩) ∧
      polyBlockBody.denote (.cons S (.cons O .nil)) =
        ![evalLets ρ 10 polyLets 43, evalLets ρ 10 polyLets 44, evalLets ρ 10 polyLets 45,
          evalLets ρ 10 polyLets 48, evalLets ρ 10 polyLets 49] := by
  have hA : ∀ i (h : i < 10), stackGet S (BitVec.ofNat 64 i).toNat = S ⟨i, h⟩ := fun i h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact stackGet_id S ⟨i, h⟩
  refine ⟨loadVals S (fun _ => stackGet S (BitVec.ofNat 64 0).toNat) 1 (List.range' 1 9),
    ?_, ?_⟩
  · intro i hi
    rw [loadVals_apply]
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_right (by omega)]
      exact hA 0 (by omega)
    · rw [ite_eq_left (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_range', show 1 + 1 * (i - 1) = i by omega]
      exact hA i hi
  · unfold polyBlockBody
    refine genLoad_denote _ 0 _ _ S rfl _ fun ρ0 V0 v0 hρ0 hv0 => ?_
    refine genLoads_denote _ _ 1 _ _ V0 S (hρ0 _ _)
      (fun _ => stackGet S (BitVec.ofNat 64 0).toNat) (fun _ => hv0) _
      fun ρ1 V1 env1 hρ1 henv1 => ?_
    refine genLetsR_denote _ 10 env1 _ V1 _ henv1 _ fun ρ2 V2 env2 hρ2 henv2 => ?_
    refine (genStoresIdx_denote polyStores (ρ2 _ (ρ1 _ (ρ0 _ (.there .here)))) env2 V2 O
      ((hρ2 _ _).trans ((hρ1 _ _).trans (hρ0 _ _))) _ henv2 (by decide)).trans ?_
    generalize evalLets _ 10 polyLets = E
    funext j
    fin_cases j <;> simp [polyStores, stackSet]

end CatCrypt.Crypto.SecureCompilation.HashTemplate