/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHash
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha2

/-!
# The SHA-2 compression functions as round-based hash functions

`sha2RoundHash P` is the SHA-2 compression function at the parameters `P` (FIPS 180-4) as a
`RoundHash`. The state has 24 words: the eight working words and a window of the last sixteen
schedule words, the schedule word `W s` in the slot `s % 16`.

## Main results

* `sha2RoundHash_ref`: its reference function is `Sha2FamilyParams.sha2CompressRef`.
* `sha2RoundHash_body_value`: its program returns `Sha2FamilyParams.sha2CompressRef`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open Sha2FamilyParams (smallS sha2RoundRef)

/-! ## 1. The round on the working words and the schedule window -/

/-- The position of the working word `i` in the state. -/
def sha2Work (i : Fin 8) : Fin 24 := ⟨i.val, by omega⟩

/-- The position of the schedule word `W s` in the state. -/
def sha2Slot (s : Nat) : Fin 24 := ⟨8 + s % 16, by omega⟩

/-- The schedule word of the round `t` from the window: the slot of `t` for `t < 16`, and the
    schedule recursion on the window otherwise. -/
def sha2WinRef (P : Sha2FamilyParams) (t : Nat) (v : Fin 24 → BitVec P.w) : BitVec P.w :=
  if t < 16 then v (sha2Slot t)
  else smallS P.smallSigma1 (v (sha2Slot (t + 14))) + v (sha2Slot (t + 9)) +
    smallS P.smallSigma0 (v (sha2Slot (t + 1))) + v (sha2Slot t)

/-- The state with the working words `a` and the word `x` in the slot of `t`, the other slots
    from `v`. -/
def sha2Join {α : Type} (t : Nat) (a : Fin 8 → α) (x : α) (v : Fin 24 → α) (i : Fin 24) : α :=
  if h : i.val < 8 then a ⟨i.val, h⟩ else if i = sha2Slot t then x else v i

/-- The round `t` on the working words and the window. -/
def sha2WinRoundRef (P : Sha2FamilyParams) (t : Nat) (v : Fin 24 → BitVec P.w) :
    Fin 24 → BitVec P.w :=
  sha2Join t (sha2RoundRef P (fun i => v (sha2Work i)) (P.K.getD t 0) (sha2WinRef P t v))
    (sha2WinRef P t v) v

/-- The number of the schedule word of the round `t`, bound first for `t ≥ 16`. -/
def sha2WinLets (P : Sha2FamilyParams) (t : Nat) (q : (Fin 24 → Nat) × LetSt P.w) :
    Nat × LetSt P.w :=
  if t < 16 then (q.1 (sha2Slot t), q.2)
  else q.2.push (schedE P ((List.range 16).map fun j => q.1 (sha2Slot (t + j))) 16)

/-- The symbolic round `t` on the working words and the window. -/
def sha2WinRoundLets (P : Sha2FamilyParams) (t : Nat) (q : (Fin 24 → Nat) × LetSt P.w) :
    (Fin 24 → Nat) × LetSt P.w :=
  let p := sha2WinLets P t q
  let r := roundLets P (P.K.getD t 0) p.1 (fun i => q.1 (sha2Work i)) p.2
  (sha2Join t r.1 p.1 q.1, r.2)

/-- The symbolic schedule word evaluates to `sha2WinRef`. -/
theorem sha2WinLets_spec (P : Sha2FamilyParams) (t : Nat) (ρ : Nat → BitVec P.w)
    (q : (Fin 24 → Nat) × LetSt P.w) (v : Fin 24 → BitVec P.w) (hq : StateInv 24 ρ q v) :
    (sha2WinLets P t q).2.Good 24 ∧ q.2.Ext (sha2WinLets P t q).2 ∧
      (sha2WinLets P t q).1 < (sha2WinLets P t q).2.next ∧
      (sha2WinLets P t q).2.val 24 ρ (sha2WinLets P t q).1 = sha2WinRef P t v := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  by_cases ht : t < 16
  · simp [sha2WinLets, sha2WinRef, ht, hg, hlt, LetSt.Ext.refl]
  · simp only [sha2WinLets, sha2WinRef, ht, ite_false]
    refine ⟨LetSt.push_good _ hg, LetSt.Ext.push _ _, by simp [LetSt.push], ?_⟩
    rw [LetSt.push_val _ hg]
    simp [LetSt.push, schedE_eval]

/-- The symbolic round evaluates to `sha2WinRoundRef`. -/
theorem sha2WinRoundLets_stateInv (P : Sha2FamilyParams) (t : Nat) (ρ : Nat → BitVec P.w)
    (q : (Fin 24 → Nat) × LetSt P.w) (v : Fin 24 → BitVec P.w) (hq : StateInv 24 ρ q v) :
    StateInv 24 ρ (sha2WinRoundLets P t q) (sha2WinRoundRef P t v) := by
  obtain ⟨g1, e1, l1, v1⟩ := sha2WinLets_spec P t ρ q v hq
  obtain ⟨hg, hlt, rfl⟩ := hq
  have hst : ∀ i, q.1 i < (sha2WinLets P t q).2.next := fun i =>
    (hlt i).trans_le (e1.next_le hg g1)
  obtain ⟨g2, e2, l2, v2⟩ := roundLets_spec P ρ (P.K.getD t 0) (sha2WinLets P t q).1
    (fun i => q.1 (sha2Work i)) (sha2WinLets P t q).2 g1 fun i => hst _
  have n2 := e2.next_le g1 g2
  have hold : ∀ i, (sha2WinLets P t q).2.val 24 ρ (q.1 i) = q.2.val 24 ρ (q.1 i) := fun i =>
    e1.val_eq hg ρ _ (hlt i)
  simp only [hold, v1] at v2
  refine ⟨g2, fun i => ?_, funext fun i => ?_⟩
  · simp only [sha2WinRoundLets, sha2Join]
    split_ifs
    exacts [l2 _, l1.trans_le n2, (hst i).trans_le n2]
  · simp only [sha2WinRoundLets, sha2WinRoundRef, sha2Join]
    split_ifs with h
    exacts [congrFun v2 ⟨i.val, h⟩, (e2.val_eq g1 ρ _ l1).trans v1,
      (e2.val_eq g1 ρ _ (hst i)).trans (hold i)]

/-- The word numbers of the eight sums of a chaining word and a working word. -/
def sha2WinFeedLets (P : Sha2FamilyParams) (q : (Fin 24 → Nat) × LetSt P.w) :
    (Fin 8 → Nat) × LetSt P.w :=
  let r := feedLets P (fun i => q.1 (sha2Work i)) (List.finRange 8) q.2
  (fun i => (r.1.getD i.val (0, 0)).2, r.2)

/-- The symbolic feed-forward evaluates to the sums of the chaining and the working words. -/
theorem sha2WinFeedLets_val (P : Sha2FamilyParams) (ρ : Nat → BitVec P.w)
    (q : (Fin 24 → Nat) × LetSt P.w) (v : Fin 24 → BitVec P.w) (hq : StateInv 24 ρ q v)
    (i : Fin 8) : (sha2WinFeedLets P q).2.val 24 ρ ((sha2WinFeedLets P q).1 i) =
      ρ i.val + v (sha2Work i) := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  obtain ⟨-, -, h⟩ := feedLets_spec P ρ (fun i => q.1 (sha2Work i)) (List.finRange 8) q.2 hg
    fun i => hlt _
  obtain ⟨h1, h2⟩ := h i.val (by simp)
  have hi : q.2.val 24 ρ i.val = ρ i.val := evalLets_of_lt _ _ _ _ (by omega)
  simp only [sha2WinFeedLets, h1, h2]
  simp [hi]

/-- **The SHA-2 compression function at `P` as a round-based hash function**: the array words
    are the eight chaining words and the sixteen message words, there are no register words,
    and the input words are the initial state. -/
def sha2RoundHash (P : Sha2FamilyParams) : RoundHash where
  w := P.w
  nMem := 24
  nReg := 0
  nSt := 24
  nOut := 8
  rounds := P.rounds
  nMem_le := by decide
  nOut_le := by decide
  initRef I := I
  roundRef t _ v := sha2WinRoundRef P t v
  feedRef I v i := I (sha2Work i) + v (sha2Work i)
  init := (fun i => i.val, ⟨24, []⟩)
  round t q := sha2WinRoundLets P t q
  feed q := sha2WinFeedLets P q
  init_spec _ := ⟨rfl, fun i => i.isLt, rfl⟩
  round_spec t ρ q v hq := sha2WinRoundLets_stateInv P t ρ q v hq
  feed_spec ρ q v hq := funext fun i => sha2WinFeedLets_val P ρ q v hq i

/-! ## 2. The window and the message schedule -/

/-- After `t` rounds the working words are those of the compression, and the window holds the
    last sixteen schedule words bound so far. -/
def Sha2WinInv (P : Sha2FamilyParams) (H : Fin 8 → BitVec P.w) (M : Fin 16 → BitVec P.w)
    (t : Nat) (v : Fin 24 → BitVec P.w) : Prop :=
  (fun i => v (sha2Work i)) = (List.range t).foldl
      (fun s t => sha2RoundRef P s (P.K.getD t 0) (P.schedule M t)) H ∧
    ∀ s, s < max 16 t → max 16 t ≤ s + 16 → v (sha2Slot s) = P.schedule M s

/-- The schedule word read from the window is `W t`. -/
theorem Sha2WinInv.winRef {P : Sha2FamilyParams} {H : Fin 8 → BitVec P.w}
    {M : Fin 16 → BitVec P.w} {t : Nat} {v : Fin 24 → BitVec P.w} (h : Sha2WinInv P H M t v) :
    sha2WinRef P t v = P.schedule M t := by
  by_cases ht : t < 16
  · simp only [sha2WinRef, ht, ite_true]
    exact h.2 t (by omega) (by omega)
  · have hs : ∀ a b, a % 16 = b % 16 → sha2Slot a = sha2Slot b := fun a b hab => by
      simp only [sha2Slot, hab]
    simp only [sha2WinRef, ht, ite_false]
    rw [P.schedule_ge M t (by omega), hs (t + 14) (t - 2) (by omega),
      hs (t + 9) (t - 7) (by omega), hs (t + 1) (t - 15) (by omega), hs t (t - 16) (by omega),
      h.2 (t - 2) (by omega) (by omega), h.2 (t - 7) (by omega) (by omega),
      h.2 (t - 15) (by omega) (by omega), h.2 (t - 16) (by omega) (by omega)]

/-- A round preserves the window invariant. -/
theorem Sha2WinInv.step {P : Sha2FamilyParams} {H : Fin 8 → BitVec P.w}
    {M : Fin 16 → BitVec P.w} {t : Nat} {v : Fin 24 → BitVec P.w} (h : Sha2WinInv P H M t v) :
    Sha2WinInv P H M (t + 1) (sha2WinRoundRef P t v) := by
  refine ⟨?_, fun s hs hs' => ?_⟩
  · rw [List.range_succ, List.foldl_append, ← h.1]
    funext i
    simp [sha2WinRoundRef, sha2Join, sha2Work, h.winRef]
  · by_cases hst : s = t
    · subst hst
      simp [sha2WinRoundRef, sha2Join, h.winRef, sha2Slot]
    · have hne : s % 16 ≠ t % 16 := by omega
      rw [← h.2 s (by omega) (by omega)]
      simp [sha2WinRoundRef, sha2Join, sha2Slot, hne]

/-- The invariant holds after every number of rounds. -/
theorem sha2WinInv_foldl (P : Sha2FamilyParams) (H : Fin 8 → BitVec P.w)
    (M : Fin 16 → BitVec P.w) (n : Nat) : Sha2WinInv P H M n
      ((List.range n).foldl (fun v t => sha2WinRoundRef P t v) (sha2InWords H M)) := by
  induction n with
  | zero =>
      refine ⟨by funext i; simp [sha2InWords, sha2Work], fun s hs _ => ?_⟩
      have hs : s < 16 := by omega
      rw [P.schedule_lt M s hs]
      simp [sha2InWords, sha2Slot, Nat.mod_eq_of_lt hs]
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      exact ih.step

/-- **The reference function of the SHA-2 instance is `sha2CompressRef`**, at the input array
    of the chaining words `H` and the message words `M`. -/
theorem sha2RoundHash_ref (P : Sha2FamilyParams) (H : Fin 8 → BitVec P.w)
    (M : Fin 16 → BitVec P.w) :
    (sha2RoundHash P).ref (Fin.append (sha2InWords H M) ![]) = P.sha2CompressRef H M := by
  have hI : Fin.append (sha2InWords H M) (![] : Fin 0 → BitVec P.w) = sha2InWords H M := by
    funext i
    exact Fin.append_left (sha2InWords H M) ![] i
  have h : (sha2RoundHash P).ref (sha2InWords H M) = P.sha2CompressRef H M := by
    funext i
    have hH (j : Fin 8) : sha2InWords H M (sha2Work j) = H j := by simp [sha2InWords, sha2Work]
    exact congrArg₂ (· + ·) (hH i) (congrFun (sha2WinInv_foldl P H M P.rounds).1 i)
  exact (congrArg (sha2RoundHash P).ref hI).trans h

/-- **The value of the SHA-2 instance**: at the input array of the chaining words `H` and the
    message words `M`, and any contents `O` of the output array, the program of the record
    returns `sha2CompressRef P H M`. -/
theorem sha2RoundHash_body_value (P : Sha2FamilyParams) (H : Fin 8 → BitVec P.w)
    (M : Fin 16 → BitVec P.w) (O : Fin 8 → BitVec P.w) :
    (sha2RoundHash P).body.denote (.cons (sha2InWords H M) (.cons O .nil)) =
      P.sha2CompressRef H M :=
  ((sha2RoundHash P).body_value (sha2InWords H M) ![] O).trans (sha2RoundHash_ref P H M)

end CatCrypt.Crypto.SecureCompilation.HashTemplate
