/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHash
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Keccak
import Batteries.Data.Fin.Fold

/-!
# Keccak-f[1600] as a round-based hash function

`keccakRoundHash` is the permutation Keccak-f[1600] of FIPS 202 as a `RoundHash` with 24
rounds, from the let-lists of `HashTemplate.Keccak`. The state has 25 words, the lane `(x, y)`
at the index `5 * y + x`.

## Main results

* `keccakRoundHash_ref`: its reference function is `Primitives.Keccak.keccakF`.
* `keccakRoundHash_body_value`: its program returns `Primitives.Keccak.keccakF`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open Primitives.Keccak (KState keccakRound roundConstant keccakF)

/-- The lanes of the array of a Keccak state are the state. -/
theorem keccakTOfArr_toArr (a : KState) : keccakTOfArr (keccakTToArr a) = a := by
  funext x y
  have hx : keccakTX ⟨5 * y.val + x.val, by omega⟩ = x := Fin.ext (by simp only [keccakTX]; omega)
  have hy : keccakTY ⟨5 * y.val + x.val, by omega⟩ = y := Fin.ext (by simp only [keccakTY]; omega)
  exact congrArg₂ a hx hy

/-- The array of the lanes of an array of 25 words is the array. -/
theorem keccakTToArr_ofArr (A : Fin 25 → BitVec 64) : keccakTToArr (keccakTOfArr A) = A := by
  funext i
  exact congrArg A (Fin.ext (by simp only [keccakTX, keccakTY]; omega))

/-- The symbolic Keccak round `r` on 25 words numbered in the order of the array. -/
def keccakArrRoundLets (r : Nat) (q : (Fin 25 → Nat) × LetSt 64) : (Fin 25 → Nat) × LetSt 64 :=
  let q' := keccakTRoundLets (roundConstant r) (fun x y => q.1 ⟨5 * y.val + x.val, by omega⟩) q.2
  (fun i => q'.1 (keccakTX i) (keccakTY i), q'.2)

/-- The symbolic round on 25 words evaluates to `keccakRound` on the array of the state. -/
theorem keccakArrRoundLets_stateInv (r : Nat) (ρ : Nat → BitVec 64)
    (q : (Fin 25 → Nat) × LetSt 64) (v : Fin 25 → BitVec 64) (hq : StateInv 25 ρ q v) :
    StateInv 25 ρ (keccakArrRoundLets r q)
      (keccakTToArr (keccakRound (keccakTOfArr v) (roundConstant r))) := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  obtain ⟨hg', hlt', hv'⟩ := keccakTRoundLets_spec ρ (roundConstant r)
    (fun x y => q.1 ⟨5 * y.val + x.val, by omega⟩, q.2) _ ⟨hg, fun _ _ => hlt _, fun _ _ => rfl⟩
  exact ⟨hg', fun i => hlt' _ _, funext fun i => hv' _ _⟩

/-- **Keccak-f[1600] as a round-based hash function**: the 25 lanes are the array words, there
    are no register words, and the output words are the last state. -/
def keccakRoundHash : RoundHash where
  w := 64
  nMem := 25
  nReg := 0
  nSt := 25
  nOut := 25
  rounds := 24
  nMem_le := by decide
  nOut_le := by decide
  initRef I := I
  roundRef r _ v := keccakTToArr (keccakRound (keccakTOfArr v) (roundConstant r))
  feedRef _ v := v
  init := (fun i => i.val, ⟨25, []⟩)
  round r q := keccakArrRoundLets r q
  feed q := q
  init_spec _ := ⟨rfl, fun i => i.isLt, rfl⟩
  round_spec r ρ q v hq := keccakArrRoundLets_stateInv r ρ q v hq
  feed_spec _ _ _ hq := hq.2.2

/-- The rounds on the array of 25 words are `keccakF` on the state. -/
theorem keccakArr_foldl (A : Fin 25 → BitVec 64) :
    (List.range 24).foldl (fun v r =>
      keccakTToArr (keccakRound (keccakTOfArr v) (roundConstant r))) A =
      keccakTToArr (keccakF (keccakTOfArr A)) := by
  have h : ∀ (l : List Nat) (a : KState), l.foldl (fun v r => keccakTToArr
      (keccakRound (keccakTOfArr v) (roundConstant r))) (keccakTToArr a) =
        keccakTToArr (l.foldl (fun s r => keccakRound s (roundConstant r)) a) := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih => simp [keccakTOfArr_toArr, ih]
  have hF : keccakF (keccakTOfArr A) = (List.range 24).foldl
      (fun s r => keccakRound s (roundConstant r)) (keccakTOfArr A) := by
    rw [keccakF, Fin.foldl_eq_foldl_finRange, ← List.map_coe_finRange_eq_range, List.foldl_map]
  rw [hF, ← h, keccakTToArr_ofArr]

/-- **The reference function of the Keccak instance is `keccakF`** on the lanes. -/
theorem keccakRoundHash_ref (A : Fin 25 → BitVec 64) :
    keccakRoundHash.ref (Fin.append A ![]) = keccakTToArr (keccakF (keccakTOfArr A)) := by
  have hA : Fin.append A (![] : Fin 0 → BitVec 64) = A := by
    funext i
    exact Fin.append_left A ![] i
  exact (congrArg keccakRoundHash.ref hA).trans (keccakArr_foldl A)

/-- **The value of the Keccak instance**: at the lanes `A` and any contents `O` of the output
    array, the program of the record returns the lanes of `keccakF`. -/
theorem keccakRoundHash_body_value (A O : Fin 25 → BitVec 64) :
    keccakRoundHash.body.denote (.cons A (.cons O .nil)) =
      keccakTToArr (keccakF (keccakTOfArr A)) :=
  (keccakRoundHash.body_value A ![] O).trans (keccakRoundHash_ref A)

end CatCrypt.Crypto.SecureCompilation.HashTemplate
