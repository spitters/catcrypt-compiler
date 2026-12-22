/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHash
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Blake2

/-!
# BLAKE2 as a round-based hash function

`blake2RoundHash P` is the compression function of BLAKE2 at the parameters `P` as a
`RoundHash`, from the let-lists of `HashTemplate.Blake2`.

## Main results

* `blake2RoundHash_ref`: its reference function is `blake2CompressRef`.
* `blake2RoundHash_body_value`: its program returns `blake2CompressRef`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect

/-- The initial state of BLAKE2 as a specification at every value of the input words. -/
theorem blake2InitLets_stateInv (P : Blake2Params) (ρ : Nat → BitVec P.w) :
    StateInv 27 ρ (blake2InitLets P)
      (P.initRef (fun i => ρ i.val) (ρ 24) (ρ 25) (ρ 26)) := by
  refine blake2InitLets_spec P (fun i => ρ i.val) (fun j => ρ (8 + j.val))
    ![ρ 24, ρ 25, ρ 26] ρ fun i hi => ?_
  unfold blake2Inputs
  split_ifs with h h' h''
  · rfl
  · exact congrArg ρ (by simp only; omega)
  · obtain rfl | rfl | rfl : i = 24 ∨ i = 25 ∨ i = 26 := by omega
    all_goals rfl
  · omega

/-- The finalisation of BLAKE2 on a state holding the values `v`. -/
theorem blake2FeedLets_stateInv (P : Blake2Params) (ρ : Nat → BitVec P.w)
    (q : (Fin 16 → Nat) × LetSt P.w) (v : Fin 16 → BitVec P.w) (hq : StateInv 27 ρ q v)
    (i : Fin 8) :
    (blake2FeedLets P q.1 (List.finRange 8) q.2).2.val 27 ρ (q.2.next + i.val) =
      ρ i.val ^^^ v ⟨i.val, by omega⟩ ^^^ v ⟨i.val + 8, by omega⟩ := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  obtain ⟨-, -, hf⟩ := blake2FeedLets_spec P ρ q.1 (List.finRange 8) q.2 hg hlt
  have h := (hf i.val (by simp)).2
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
  have hi : q.2.val 27 ρ i.val = ρ i.val := evalLets_of_lt _ _ _ _ (by omega)
  rw [h, hi]

/-- **The BLAKE2 compression function as a round-based hash function**: the chaining words
    `H i` and the message words `M j` are the array words `i` and `8 + j`, and the registers
    hold `t0`, `t1` and `f0`, as in `blake2CompressBodyP`. -/
def blake2RoundHash (P : Blake2Params) : RoundHash where
  w := P.w
  nMem := 24
  nReg := 3
  nSt := 16
  nOut := 8
  rounds := P.rounds
  nMem_le := by decide
  nOut_le := by decide
  initRef I := P.initRef (fun i => I ⟨i.val, by omega⟩) (I ⟨24, by omega⟩) (I ⟨25, by omega⟩)
    (I ⟨26, by omega⟩)
  roundRef r I v := P.blake2RoundRef (fun j => I ⟨8 + j.val, by omega⟩) v r
  feedRef I v i := I ⟨i.val, by omega⟩ ^^^ v ⟨i.val, by omega⟩ ^^^ v ⟨i.val + 8, by omega⟩
  init := blake2InitLets P
  round r q := blake2RoundLets P q r
  feed q := (fun i => q.2.next + i.val, (blake2FeedLets P q.1 (List.finRange 8) q.2).2)
  init_spec ρ := blake2InitLets_stateInv P ρ
  round_spec r ρ q v hq := blake2RoundLets_spec P ρ _ (fun _ => rfl) r q v hq
  feed_spec ρ q v hq := funext fun i => blake2FeedLets_stateInv P ρ q v hq i

/-- **The reference function of the BLAKE2 instance is `blake2CompressRef`.** -/
theorem blake2RoundHash_ref (P : Blake2Params) (H : Fin 8 → BitVec P.w)
    (M : Fin 16 → BitVec P.w) (t0 t1 f0 : BitVec P.w) :
    (blake2RoundHash P).ref (Fin.append (blake2InWords H M) ![t0, t1, f0]) =
      P.blake2CompressRef H M t0 t1 f0 := by
  have hH : (fun i : Fin 8 => Fin.append (blake2InWords H M) ![t0, t1, f0]
      ⟨i.val, by omega⟩) = H := funext fun i =>
    (Fin.append_left _ _ (⟨i.val, by omega⟩ : Fin 24)).trans (by simp [blake2InWords])
  have hM : (fun j : Fin 16 => Fin.append (blake2InWords H M) ![t0, t1, f0]
      ⟨8 + j.val, by omega⟩) = M := funext fun j =>
    (Fin.append_left _ _ (⟨8 + j.val, by omega⟩ : Fin 24)).trans (by simp [blake2InWords])
  have h0 : Fin.append (blake2InWords H M) ![t0, t1, f0] ⟨24, by omega⟩ = t0 :=
    Fin.append_right (blake2InWords H M) ![t0, t1, f0] 0
  have h1 : Fin.append (blake2InWords H M) ![t0, t1, f0] ⟨25, by omega⟩ = t1 :=
    Fin.append_right (blake2InWords H M) ![t0, t1, f0] 1
  have h2 : Fin.append (blake2InWords H M) ![t0, t1, f0] ⟨26, by omega⟩ = f0 :=
    Fin.append_right (blake2InWords H M) ![t0, t1, f0] 2
  have hs : (List.range P.rounds).foldl (fun s r => (blake2RoundHash P).roundRef r
        (Fin.append (blake2InWords H M) ![t0, t1, f0]) s)
      ((blake2RoundHash P).initRef (Fin.append (blake2InWords H M) ![t0, t1, f0])) =
      (List.range P.rounds).foldl (P.blake2RoundRef M) (P.initRef H t0 t1 f0) := by
    simp only [blake2RoundHash]
    rw [hH, hM, h0, h1, h2]
  exact funext fun i : Fin 8 => congrArg₂ (fun (h : BitVec P.w) (v : Fin 16 → BitVec P.w) =>
    h ^^^ v ⟨i.val, by omega⟩ ^^^ v ⟨i.val + 8, by omega⟩) (congrFun hH i) hs

/-- **The value of the BLAKE2 instance**: at the input array `blake2InWords H M`, the registers
    `t0`, `t1`, `f0` and any contents `O` of the output array, the program of the record
    returns `blake2CompressRef`. -/
theorem blake2RoundHash_body_value (P : Blake2Params) (H : Fin 8 → BitVec P.w)
    (M : Fin 16 → BitVec P.w) (t0 t1 f0 : BitVec P.w) (O : Fin 8 → BitVec P.w) :
    (blake2RoundHash P).body.denote
        (.cons (blake2InWords H M) (.cons t0 (.cons t1 (.cons f0 (.cons O .nil))))) =
      P.blake2CompressRef H M t0 t1 f0 :=
  ((blake2RoundHash P).body_value (blake2InWords H M) ![t0, t1, f0] O).trans
    (blake2RoundHash_ref P H M t0 t1 f0)

end CatCrypt.Crypto.SecureCompilation.HashTemplate
