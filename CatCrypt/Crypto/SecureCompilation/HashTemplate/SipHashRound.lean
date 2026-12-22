/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHashKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Keccak

/-!
# The SipHash compression as a round-based hash function

`sipRoundHash c` is the absorption of one message word `m` in SipHash with `c` compression
rounds: `m` is added by `xor` to `v3`, `c` applications of `SipRound` follow, and `m` is added
by `xor` to `v0`. The four state words are the array words and `m` is the register word. The
words of the reference round `sipRoundRef` are the right-hand sides of the theorems
`sipV0Com_spec`, …, `sipV3Com_spec` of `SipHashRoundGoldenPath`. The finalisation of SipHash
with `d` rounds is the instance `c = d` at `m = 0`.

## Main definitions

* `sipRoundRef`, `sipCompressRef`: the reference round and compression.
* `sipRoundHash`: the record.

## Main results

* `sipRoundHash_ref`: the reference function of the record is `sipCompressRef`.
* `sipRoundHash_body_value`: its program returns `sipCompressRef`.
* `sipRoundHash_fits`: the record has a narrow kernel.
* `sipRoundHash_kernelAbi_correct`: an accepted record gives a linked kernel of the SipHash
  compression.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)

/-! ## 1. The reference function -/

/-- **`SipRound`** on the state words `v0, …, v3`. -/
def sipRoundRef (v : Fin 4 → BitVec 64) : Fin 4 → BitVec 64 :=
  let c1 := (v 1).rotateLeft 13 ^^^ (v 0 + v 1)
  let c3 := (v 3).rotateLeft 16 ^^^ (v 2 + v 3)
  ![(v 0 + v 1).rotateLeft 32 + c3, c1.rotateLeft 17 ^^^ ((v 2 + v 3) + c1),
    ((v 2 + v 3) + c1).rotateLeft 32, c3.rotateLeft 21 ^^^ ((v 0 + v 1).rotateLeft 32 + c3)]

/-- The state `v` with the word `m` added by `xor` at the position `k`. -/
def sipXor (k : Fin 4) (v : Fin 4 → BitVec 64) (m : BitVec 64) : Fin 4 → BitVec 64 :=
  fun i => if i = k then v i ^^^ m else v i

/-- **The SipHash compression** with `c` rounds of the message word `m` into the state `v`. -/
def sipCompressRef (c : Nat) (v : Fin 4 → BitVec 64) (m : BitVec 64) : Fin 4 → BitVec 64 :=
  sipXor 0 ((List.range c).foldl (fun s _ => sipRoundRef s) (sipXor 3 v m)) m

/-! ## 2. The let-lists -/

/-- The nine expressions of `SipRound` on the words numbered `st`, bound from the word
    numbered `n`. -/
def sipRoundE (st : Fin 4 → Nat) (n : Nat) : List (WExp 64) :=
  [.bin .add (.var (st 0)) (.var (st 1)),
    .bin .add (.var (st 2)) (.var (st 3)),
    .bin .xor (keccakTRotl 13 (.var (st 1))) (.var n),
    .bin .xor (keccakTRotl 16 (.var (st 3))) (.var (n + 1)),
    .bin .add (keccakTRotl 32 (.var n)) (.var (n + 3)),
    .bin .add (.var (n + 1)) (.var (n + 2)),
    .bin .xor (keccakTRotl 17 (.var (n + 2))) (.var (n + 5)),
    keccakTRotl 32 (.var (n + 5)),
    .bin .xor (keccakTRotl 21 (.var (n + 3))) (.var (n + 4))]

/-- The symbolic `SipRound`. -/
def sipRoundLets (q : (Fin 4 → Nat) × LetSt 64) : (Fin 4 → Nat) × LetSt 64 :=
  (![q.2.next + 4, q.2.next + 6, q.2.next + 7, q.2.next + 8],
    keccakTPushAll (sipRoundE q.1 q.2.next) q.2)

/-- The addition by `xor` of the message word, numbered `4`, at the position `k`. -/
def sipXorLets (k : Fin 4) (q : (Fin 4 → Nat) × LetSt 64) : (Fin 4 → Nat) × LetSt 64 :=
  (fun i => if i = k then q.2.next else q.1 i, (q.2.push (.bin .xor (.var (q.1 k)) (.var 4))).2)

/-- The symbolic `SipRound` evaluates to `sipRoundRef`. -/
theorem sipRoundLets_stateInv (ρ : Nat → BitVec 64) (q : (Fin 4 → Nat) × LetSt 64)
    (v : Fin 4 → BitVec 64) (hq : StateInv 5 ρ q v) :
    StateInv 5 ρ (sipRoundLets q) (sipRoundRef v) := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  have hval : (keccakTPushAll (sipRoundE q.1 q.2.next) q.2).val 5 ρ =
      evalLets (q.2.val 5 ρ) q.2.next (sipRoundE q.1 q.2.next) := by
    have h := LetSt.val_extend ρ hg (q.2.next + (sipRoundE q.1 q.2.next).length)
      (sipRoundE q.1 q.2.next).reverse
    rw [List.reverse_reverse] at h
    exact h
  have h0 : ∀ i, q.1 i ≠ q.2.next := by grind
  have h1 : ∀ i k, q.1 i ≠ q.2.next + k := by grind
  constructor
  · simp only [LetSt.Good, sipRoundLets, keccakTPushAll, sipRoundE, List.length_append,
      List.length_reverse, List.length_cons, List.length_nil] at hg ⊢
    omega
  constructor
  · intro i
    fin_cases i <;> simp [sipRoundLets, keccakTPushAll, sipRoundE]
  · funext i
    simp only [sipRoundLets, hval, sipRoundRef]
    fin_cases i <;> simp [sipRoundE, evalLets, WExp.eval, JasminBinOp.apply, keccakTRotl_eval,
      h0, h1, Nat.add_assoc]

/-- The symbolic addition of the message word evaluates to `sipXor`. -/
theorem sipXorLets_stateInv (k : Fin 4) (ρ : Nat → BitVec 64) (q : (Fin 4 → Nat) × LetSt 64)
    (v : Fin 4 → BitVec 64) (hq : StateInv 5 ρ q v) :
    StateInv 5 ρ (sipXorLets k q) (sipXor k v (ρ 4)) := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  have h0 : ∀ i, q.1 i ≠ q.2.next := by grind
  have h4 : q.2.val 5 ρ 4 = ρ 4 := evalLets_of_lt _ _ _ _ (by omega)
  constructor
  · exact LetSt.push_good _ hg
  constructor
  · intro i
    have := hlt i
    simp only [sipXorLets, LetSt.push]
    grind
  · funext i
    simp only [sipXorLets, LetSt.push_val _ hg, sipXor]
    by_cases h : i = k <;> simp [h, h0, h4, WExp.eval, JasminBinOp.apply]

/-! ## 3. The record -/

/-- **The SipHash compression with `c` rounds as a round-based hash function**: the state
    words are the array words and the message word is the register word. -/
def sipRoundHash (c : Nat) : RoundHash where
  w := 64
  nMem := 4
  nReg := 1
  nSt := 4
  nOut := 4
  rounds := c
  nMem_le := by decide
  nOut_le := by decide
  initRef I := sipXor 3 (fun i => I ⟨i.val, by omega⟩) (I ⟨4, by omega⟩)
  roundRef _ _ v := sipRoundRef v
  feedRef I v := sipXor 0 v (I ⟨4, by omega⟩)
  init := sipXorLets 3 (fun i => i.val, ⟨5, []⟩)
  round _ q := sipRoundLets q
  feed q := sipXorLets 0 q
  init_spec ρ := sipXorLets_stateInv 3 ρ _ _ ⟨rfl, fun i => i.isLt.trans (by decide), rfl⟩
  round_spec _ ρ q v hq := sipRoundLets_stateInv ρ q v hq
  feed_spec ρ q v hq := (sipXorLets_stateInv 0 ρ q v hq).2.2

/-- **The reference function of the SipHash record is `sipCompressRef`.** -/
theorem sipRoundHash_ref (c : Nat) (v : Fin 4 → BitVec 64) (m : BitVec 64) :
    (sipRoundHash c).ref (Fin.append v ![m]) = sipCompressRef c v m := by
  have hv : (fun i : Fin 4 => Fin.append v ![m] ⟨i.val, by omega⟩) = v :=
    funext fun i => Fin.append_left v ![m] i
  have hm : Fin.append v ![m] ⟨4, by omega⟩ = m := Fin.append_right v ![m] 0
  simp only [RoundHash.ref, sipRoundHash, sipCompressRef]
  rw [hv, hm]

/-- **The value of the SipHash record**: at the state `v`, the message word `m` and any
    contents `O` of the output array, the program returns `sipCompressRef c v m`. -/
theorem sipRoundHash_body_value (c : Nat) (v O : Fin 4 → BitVec 64) (m : BitVec 64) :
    (sipRoundHash c).body.denote (.cons v (.cons m (.cons O .nil))) = sipCompressRef c v m :=
  ((sipRoundHash c).body_value v ![m] O).trans (sipRoundHash_ref c v m)

/-! ## 4. The kernel -/

/-- The SipHash record has a narrow kernel. -/
theorem sipRoundHash_fits (c : Nat) : (sipRoundHash c).Fits :=
  ⟨(by decide : NarrowWords.wideW 64 = 64), (by decide : 1 ≤ 4), (by decide : 8 * 4 ≤ 2 ^ 64)⟩

/-- **The reference function of the SipHash record on source values**: the output array and
    the state decoded as four words, the message word as one word, and `sipCompressRef`. -/
theorem sipRoundHash_refVals (c : Nat) (ov mv sv : Value) :
    (sipRoundHash c).refVals [ov, mv, sv] =
      (dec (.arr 4 (.word 64)) ov).bind fun _ =>
      (dec (.arr 4 (.word 64)) sv).bind fun s =>
      (dec (.word 64) mv).bind fun m => some (sipCompressRef c s m) := by
  have hd : decRegs 1 [ov, mv, sv] = (dec (.word 64) mv).bind fun m => some ![m] := by
    unfold decRegs
    cases h : dec (.word 64) mv
    · simp [h]
    · rw [dite_eq_left fun i => by simp [h]]
      exact congrArg some (funext fun i => by simp [h])
  have hl (n : Nat) (x : Fin n → BitVec 64) : lowWords 64 x = x := by
    funext i
    simp [lowWords]
  unfold RoundHash.refVals
  refine (ite_eq_left rfl).trans ?_
  refine Option.bind_congr fun o _ => Option.bind_congr fun s _ => ?_
  refine (congrArg (fun x => Option.bind x _) hd).trans ?_
  refine (Option.bind_assoc ..).trans ?_
  refine Option.bind_congr fun m _ => ?_
  refine (ite_eq_left ⟨fun i => (o i).isLt, fun i => (s i).isLt, fun i => BitVec.isLt _⟩).trans ?_
  refine congrArg some ?_
  exact (congrArg₂ (fun x y => (sipRoundHash c).ref (Fin.append x y)) (hl 4 s) (hl 1 ![m])).trans
    (sipRoundHash_ref c s m)

/-- **An accepted SipHash record gives a linked kernel of the SipHash compression** with `c`
    rounds: the code meets its contract at the System V convention, the function is a linked
    kernel, and on an output array `ov`, a message word `mv` and a state array `sv` its
    meaning is `sipCompressRef c`. -/
theorem sipRoundHash_kernelAbi_correct (c : Nat) {name : String}
    (h : (sipRoundHash c).accepts name = true) :
    (RoundHash.kernelAbi (sipRoundHash_fits c) h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi (sipRoundHash_fits c) h) ∧
      ∀ ov mv sv, (RoundHash.kernelAbi (sipRoundHash_fits c) h).sem [ov, mv, sv] =
        ((dec (.arr 4 (.word 64)) ov).bind fun _ =>
          (dec (.arr 4 (.word 64)) sv).bind fun s =>
          (dec (.word 64) mv).bind fun m => some (sipCompressRef c s m)).map
            fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun ov mv sv =>
    congrArg (Option.map _) (sipRoundHash_refVals c ov mv sv)⟩

end CatCrypt.Crypto.SecureCompilation.HashTemplate
