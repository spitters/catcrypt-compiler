/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHashKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Keccak
public import CatCrypt.Crypto.SecureCompilation.CompileFromHaxAscon

/-!
# The Ascon permutation as a round-based hash function

`asconRoundHash n` is the Ascon permutation with `n` rounds, for `n ≤ 12` the permutation
`Ascon-p[n]` of NIST SP 800-232: the round `r` uses the constant with the index `12 - n + r`.
The five state words are the array words, there are no register words, and the output words
are the last state.

## Main definitions

* `asconConst`, `asconSbox`, `asconLinear`, `asconRoundRef`: the layers of the reference round.
* `asconPermRef`: the reference permutation.
* `asconRoundHash`: the record.

## Main results

* `asconRoundRef_six`: the reference round with the constant of index 6 has the output words
  `asconLane0Spec`, …, `asconLane4Spec`.
* `asconRoundHash_ref`: the reference function of the record is `asconPermRef`.
* `asconRoundHash_body_value`: its program returns `asconPermRef`.
* `asconRoundHash_fits`: the record has a narrow kernel.
* `asconRoundHash_kernelAbi_correct`: an accepted record gives a linked kernel of the Ascon
  permutation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.CompileFromHaxAscon
  (asconLane0Spec asconLane1Spec asconLane2Spec asconLane3Spec asconLane4Spec)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)

/-! ## 1. The reference function -/

/-- The round constant `0xf0 - 0x0f * i` with the index `i < 12`. -/
def asconConst (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0xf0 - i * 0x0f)

/-- The substitution layer of Ascon: the 5-bit S-box on the bit slices `v 0, …, v 4`. -/
def asconSbox (v : Fin 5 → BitVec 64) : Fin 5 → BitVec 64 :=
  let a0 := v 0 ^^^ v 4
  let a2 := v 2 ^^^ v 1
  let a4 := v 4 ^^^ v 3
  let b0 := a0 ^^^ (~~~(v 1) &&& a2)
  let b1 := v 1 ^^^ (~~~a2 &&& v 3)
  let b2 := a2 ^^^ (~~~(v 3) &&& a4)
  let b3 := v 3 ^^^ (~~~a4 &&& a0)
  let b4 := a4 ^^^ (~~~a0 &&& v 1)
  ![b0 ^^^ b4, b1 ^^^ b0, ~~~b2, b3 ^^^ b2, b4]

/-- The linear layer of Ascon: two rotations of every word are added to it by `xor`. -/
def asconLinear (v : Fin 5 → BitVec 64) : Fin 5 → BitVec 64 :=
  ![v 0 ^^^ (v 0).rotateRight 19 ^^^ (v 0).rotateRight 28,
    v 1 ^^^ (v 1).rotateRight 61 ^^^ (v 1).rotateRight 39,
    v 2 ^^^ (v 2).rotateRight 1 ^^^ (v 2).rotateRight 6,
    v 3 ^^^ (v 3).rotateRight 10 ^^^ (v 3).rotateRight 17,
    v 4 ^^^ (v 4).rotateRight 7 ^^^ (v 4).rotateRight 41]

/-- **The Ascon round** with the constant of index `i`: the addition of the constant to the
    word `2`, the substitution layer and the linear layer. -/
def asconRoundRef (i : Nat) (v : Fin 5 → BitVec 64) : Fin 5 → BitVec 64 :=
  asconLinear (asconSbox ![v 0, v 1, v 2 ^^^ asconConst i, v 3, v 4])

/-- **The Ascon permutation** with `n` rounds, the last `n` of the twelve. -/
def asconPermRef (n : Nat) (v : Fin 5 → BitVec 64) : Fin 5 → BitVec 64 :=
  (List.range n).foldl (fun s r => asconRoundRef (12 - n + r) s) v

/-- **The reference round with the constant of index 6** has the output words
    `asconLane0Spec`, …, `asconLane4Spec` of the functions compiled from Rust. -/
theorem asconRoundRef_six (v : Fin 5 → BitVec 64) :
    asconRoundRef 6 v =
      ![asconLane0Spec (v 0) (v 1) (v 2) (v 3) (v 4),
        asconLane1Spec (v 0) (v 1) (v 2) (v 3) (v 4),
        asconLane2Spec (v 0) (v 1) (v 2) (v 3) (v 4),
        asconLane3Spec (v 0) (v 1) (v 2) (v 3) (v 4),
        asconLane4Spec (v 0) (v 1) (v 2) (v 3) (v 4)] := by
  have hc : asconConst 6 = CompileFromHaxAscon.RC := by decide
  have hn (x : BitVec 64) : x ^^^ CompileFromHaxAscon.ONES = ~~~x := by
    rw [(by decide : CompileFromHaxAscon.ONES = BitVec.allOnes 64), BitVec.xor_allOnes]
  simp [asconRoundRef, asconLinear, asconSbox, hc, asconLane0Spec, asconLane1Spec,
    asconLane2Spec, asconLane3Spec, asconLane4Spec, CompileFromHaxAscon.sboxC,
    CompileFromHaxAscon.lin, hn]

/-! ## 2. The let-lists -/

/-- The complement of the word expression `e`. -/
def asconNotE (e : WExp 64) : WExp 64 := .bin .xor e (.const (BitVec.allOnes 64))

/-- The word expression `a ^^^ (~~~b &&& c)` on numbered words. -/
def asconChiE (a b c : Nat) : WExp 64 :=
  .bin .xor (.var a) (.bin .and (asconNotE (.var b)) (.var c))

/-- The word expression of the linear layer on the word numbered `a`. -/
def asconLinE (a r s : Nat) : WExp 64 :=
  .bin .xor (.bin .xor (.var a) (.rotr r (.var a))) (.rotr s (.var a))

theorem asconNotE_eval (e : WExp 64) (ρ : Nat → BitVec 64) :
    (asconNotE e).eval ρ = ~~~(e.eval ρ) := by
  simp only [asconNotE, WExp.eval, JasminBinOp.apply, BitVec.xor_allOnes]

theorem asconChiE_eval (a b c : Nat) (ρ : Nat → BitVec 64) :
    (asconChiE a b c).eval ρ = ρ a ^^^ (~~~(ρ b) &&& ρ c) := by
  simp only [asconChiE, WExp.eval, JasminBinOp.apply, asconNotE_eval]

theorem asconLinE_eval (a r s : Nat) (ρ : Nat → BitVec 64) :
    (asconLinE a r s).eval ρ = ρ a ^^^ (ρ a).rotateRight r ^^^ (ρ a).rotateRight s := by
  simp only [asconLinE, WExp.eval, JasminBinOp.apply]

/-- The seventeen expressions of the round with the constant `c` on the words numbered `st`,
    bound from the word numbered `n`. -/
def asconRoundE (c : BitVec 64) (st : Fin 5 → Nat) (n : Nat) : List (WExp 64) :=
  [.bin .xor (.var (st 0)) (.var (st 4)),
    .bin .xor (.bin .xor (.var (st 2)) (.const c)) (.var (st 1)),
    .bin .xor (.var (st 4)) (.var (st 3)),
    asconChiE n (st 1) (n + 1),
    asconChiE (st 1) (n + 1) (st 3),
    asconChiE (n + 1) (st 3) (n + 2),
    asconChiE (st 3) (n + 2) n,
    asconChiE (n + 2) n (st 1),
    .bin .xor (.var (n + 3)) (.var (n + 7)),
    .bin .xor (.var (n + 4)) (.var (n + 3)),
    asconNotE (.var (n + 5)),
    .bin .xor (.var (n + 6)) (.var (n + 5)),
    asconLinE (n + 8) 19 28,
    asconLinE (n + 9) 61 39,
    asconLinE (n + 10) 1 6,
    asconLinE (n + 11) 10 17,
    asconLinE (n + 7) 7 41]

/-- The symbolic round with the constant of index `i`. -/
def asconRoundLets (i : Nat) (q : (Fin 5 → Nat) × LetSt 64) : (Fin 5 → Nat) × LetSt 64 :=
  (fun j => q.2.next + (12 + j.val),
    keccakTPushAll (asconRoundE (asconConst i) q.1 q.2.next) q.2)

/-- In a let-list whose expression at the position `k` uses words below `n + k` only, the word
    numbered `n + k` has the value of that expression at the final values. -/
theorem evalLets_seq {w : Nat} (es : List (WExp w)) :
    ∀ (ρ : Nat → BitVec w) (n : Nat),
      (∀ k (hk : k < es.length), keccakTVarsLt (n + k) es[k]) →
      ∀ k (hk : k < es.length), evalLets ρ n es (n + k) = es[k].eval (evalLets ρ n es) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    intro ρ n hes k hk
    cases k with
    | zero =>
      have h0 : evalLets ρ n (e :: es) n = e.eval ρ := by
        rw [evalLets, evalLets_of_lt _ _ _ _ (Nat.lt_succ_self n), ite_eq_left rfl]
      exact h0.trans (keccakTVarsLt_eval e (hes 0 hk) _ _ fun j hj =>
        (evalLets_of_lt ρ n (e :: es) j hj).symm)
    | succ k =>
      have hn : ∀ k, n + 1 + k = n + (k + 1) := by omega
      have h1 := ih (fun i => if i = n then e.eval ρ else ρ i) (n + 1)
        (fun k hk => hn k ▸ hes (k + 1) (Nat.succ_lt_succ hk)) k (Nat.lt_of_succ_lt_succ hk)
      exact hn k ▸ h1

/-- The expressions of the round use words bound before them only. -/
theorem asconRoundE_varsLt (c : BitVec 64) (st : Fin 5 → Nat) (n : Nat) (h : ∀ i, st i < n)
    (k : Nat) (hk : k < (asconRoundE c st n).length) :
    keccakTVarsLt (n + k) (asconRoundE c st n)[k] := by
  have hk' : k < 17 := hk
  have h' : ∀ i m, st i < n + m := by grind
  interval_cases k <;>
    simp [asconRoundE, asconChiE, asconNotE, asconLinE, keccakTVarsLt, h, h']

/-- The words of the round at the final values `R`: the state words are unchanged and the five
    output words are those of `asconLinear (asconSbox _)`. -/
theorem asconRoundE_eval (c : BitVec 64) (st : Fin 5 → Nat) (n : Nat) (h : ∀ i, st i < n)
    (ρ : Nat → BitVec 64) :
    (fun j : Fin 5 => evalLets ρ n (asconRoundE c st n) (n + (12 + j.val))) =
      asconLinear (asconSbox
        ![ρ (st 0), ρ (st 1), ρ (st 2) ^^^ c, ρ (st 3), ρ (st 4)]) := by
  have hs : ∀ i, evalLets ρ n (asconRoundE c st n) (st i) = ρ (st i) := by
    simp [evalLets_of_lt, h]
  have H := evalLets_seq _ ρ n (asconRoundE_varsLt c st n h)
  generalize evalLets ρ n (asconRoundE c st n) = R at hs H
  replace H : ∀ k (hk : k < 17), R (n + k) = ((asconRoundE c st n)[k]'hk).eval R := H
  have e0 := H 0 (by decide)
  have e1 := H 1 (by decide)
  have e2 := H 2 (by decide)
  have e3 := H 3 (by decide)
  have e4 := H 4 (by decide)
  have e5 := H 5 (by decide)
  have e6 := H 6 (by decide)
  have e7 := H 7 (by decide)
  have e8 := H 8 (by decide)
  have e9 := H 9 (by decide)
  have e10 := H 10 (by decide)
  have e11 := H 11 (by decide)
  simp only [asconRoundE, List.getElem_cons_zero, List.getElem_cons_succ, asconChiE_eval,
    asconNotE_eval, WExp.eval, JasminBinOp.apply, hs, Nat.add_zero]
    at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  funext j
  refine (H (12 + j.val) (by omega)).trans ?_
  fin_cases j <;>
    simp [asconRoundE, asconLinE_eval, asconLinear, asconSbox, e0, e1, e2, e3, e4, e5, e6, e7,
      e8, e9, e10, e11]

/-- The symbolic round evaluates to `asconRoundRef`. -/
theorem asconRoundLets_stateInv (i : Nat) (ρ : Nat → BitVec 64)
    (q : (Fin 5 → Nat) × LetSt 64) (v : Fin 5 → BitVec 64) (hq : StateInv 5 ρ q v) :
    StateInv 5 ρ (asconRoundLets i q) (asconRoundRef i v) := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  constructor
  · grind [LetSt.Good, asconRoundLets, keccakTPushAll, asconRoundE]
  constructor
  · intro j
    simp only [asconRoundLets, keccakTPushAll, asconRoundE, List.length_cons, List.length_nil]
    omega
  · have hval : (keccakTPushAll (asconRoundE (asconConst i) q.1 q.2.next) q.2).val 5 ρ =
        evalLets (q.2.val 5 ρ) q.2.next (asconRoundE (asconConst i) q.1 q.2.next) := by
      have h := LetSt.val_extend ρ hg
        (q.2.next + (asconRoundE (asconConst i) q.1 q.2.next).length)
        (asconRoundE (asconConst i) q.1 q.2.next).reverse
      rw [List.reverse_reverse] at h
      exact h
    simp only [asconRoundLets, hval, asconRoundRef]
    exact asconRoundE_eval _ _ _ hlt _

/-! ## 3. The record -/

/-- **The Ascon permutation with `n` rounds as a round-based hash function**: the state words
    are the array words, there are no register words, and the output words are the last
    state. -/
def asconRoundHash (n : Nat) : RoundHash where
  w := 64
  nMem := 5
  nReg := 0
  nSt := 5
  nOut := 5
  rounds := n
  nMem_le := by decide
  nOut_le := by decide
  initRef I := I
  roundRef r _ v := asconRoundRef (12 - n + r) v
  feedRef _ v := v
  init := (fun i => i.val, ⟨5, []⟩)
  round r q := asconRoundLets (12 - n + r) q
  feed q := q
  init_spec _ := ⟨rfl, fun i => i.isLt, rfl⟩
  round_spec r ρ q v hq := asconRoundLets_stateInv (12 - n + r) ρ q v hq
  feed_spec _ _ _ hq := hq.2.2

/-- **The reference function of the Ascon record is `asconPermRef`.** -/
theorem asconRoundHash_ref (n : Nat) (v : Fin 5 → BitVec 64) (t : Fin 0 → BitVec 64) :
    (asconRoundHash n).ref (Fin.append v t) = asconPermRef n v := by
  have hv : Fin.append v t = v := funext fun i => Fin.append_left v t i
  exact congrArg (asconRoundHash n).ref hv

/-- **The value of the Ascon record**: at the state `v` and any contents `O` of the output
    array, the program returns `asconPermRef n v`. -/
theorem asconRoundHash_body_value (n : Nat) (v O : Fin 5 → BitVec 64) :
    (asconRoundHash n).body.denote (.cons v (.cons O .nil)) = asconPermRef n v :=
  ((asconRoundHash n).body_value v ![] O).trans (asconRoundHash_ref n v ![])

/-! ## 4. The kernel -/

/-- The Ascon record has a narrow kernel. -/
theorem asconRoundHash_fits (n : Nat) : (asconRoundHash n).Fits :=
  ⟨(by decide : NarrowWords.wideW 64 = 64), (by decide : 0 ≤ 4), (by decide : 8 * 5 ≤ 2 ^ 64)⟩

/-- **The reference function of the Ascon record on source values**: the output array and the
    state decoded as five words, and `asconPermRef`. -/
theorem asconRoundHash_refVals (n : Nat) (ov sv : Value) :
    (asconRoundHash n).refVals [ov, sv] =
      (dec (.arr 5 (.word 64)) ov).bind fun _ =>
      (dec (.arr 5 (.word 64)) sv).bind fun s => some (asconPermRef n s) := by
  have hd : ∃ t, decRegs 0 [ov, sv] = some t := by simp [decRegs]
  have hl (x : Fin 5 → BitVec 64) : lowWords 64 x = x := by simp [funext_iff, lowWords]
  obtain ⟨t, hd⟩ := hd
  unfold RoundHash.refVals
  refine (ite_eq_left rfl).trans ?_
  refine Option.bind_congr fun o _ => Option.bind_congr fun s _ => ?_
  refine (congrArg (fun x => Option.bind x _) hd).trans ?_
  refine (ite_eq_left ⟨fun i => (o i).isLt, fun i => (s i).isLt, fun i => i.elim0⟩).trans ?_
  refine congrArg some ?_
  exact (congrArg (fun x => (asconRoundHash n).ref (Fin.append x _)) (hl s)).trans
    (asconRoundHash_ref n s _)

/-- **An accepted Ascon record gives a linked kernel of the Ascon permutation** with `n`
    rounds: the code meets its contract at the System V convention, the function is a linked
    kernel, and on an output array `ov` and a state array `sv` its meaning is
    `asconPermRef n`. -/
theorem asconRoundHash_kernelAbi_correct (n : Nat) {name : String}
    (h : (asconRoundHash n).accepts name = true) :
    (RoundHash.kernelAbi (asconRoundHash_fits n) h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi (asconRoundHash_fits n) h) ∧
      ∀ ov sv, (RoundHash.kernelAbi (asconRoundHash_fits n) h).sem [ov, sv] =
        ((dec (.arr 5 (.word 64)) ov).bind fun _ =>
          (dec (.arr 5 (.word 64)) sv).bind fun s => some (asconPermRef n s)).map
            fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun ov sv =>
    congrArg (Option.map _) (asconRoundHash_refVals n ov sv)⟩

end CatCrypt.Crypto.SecureCompilation.HashTemplate
