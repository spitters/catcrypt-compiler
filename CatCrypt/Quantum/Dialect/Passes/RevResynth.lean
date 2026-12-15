/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Traits
public import CatCrypt.Quantum.Dialect.Cancel
public import CatCrypt.Quantum.Qelib
public import CatCrypt.Quantum.QRegister

/-!
# Resynthesis of reversible gate runs

A run of the reversible statements `x`, `cx`, `ccx` and `swap` of `qelib1.inc` permutes the
computational basis states. An external search proposes a cheaper run for a block; `revCheck`
accepts it only when both runs, with distinct operands, give the same result on every basis
state and the candidate has no more Toffolis. The lowered gate lists of accepted runs have the
same matrix, so the search is outside the trusted base.

## Main definitions

* `revAct`, `revRun`: the action of a statement and of a statement list on a bit state.
* `revCheck`: the decidable check of a candidate run against a block.
* `emitRev`: the candidate of an oracle when the check accepts it, the block otherwise.
* `stateIdx`: the basis index of a bit state.

## Main results

* `listMatrix_lowerQ_mulVec_single`: the lowered list of a reversible statement maps the basis
  vector of a bit state to the basis vector of its image.
* `revCheck_sound`: an accepted candidate has the matrix of the block.
* `emitRev_matrix`: for every oracle, the emitted run has the matrix of the block.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.DisjointCommute
open CatCrypt.Quantum.Optimization.MixedCommute
open CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.OpenQASMImport (QGate lowerQ ccxGates swapCnotGates)
open CatCrypt.Quantum.Qelib (listMatrix_ccxGates)
open CatCrypt.Quantum.QRegister (bitEquiv gbit_bitEquiv_symm eq_of_gbit match_iff_gbit
  match2_iff_gbit)
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons listMatrix_append)

noncomputable section

namespace CatCrypt.Quantum.Dialect

variable {n : ℕ}

/-! ## Reversible statements on bit states -/

/-- The action of a reversible statement on a basis state. -/
def revAct : QGate n → (Fin n → Bool) → Option (Fin n → Bool)
  | .x q, s => some (Function.update s q (!s q))
  | .cx c t, s => some (Function.update s t (s t != s c))
  | .ccx c d t, s => some (Function.update s t (s t != (s c && s d)))
  | .swap a b, s => some (Function.update (Function.update s a (s b)) b (s a))
  | _, _ => none

/-- The action of a statement list. -/
def revRun (l : List (QGate n)) (s : Fin n → Bool) : Option (Fin n → Bool) :=
  l.foldlM (fun s g => revAct g s) s

/-- The check of a candidate against a block: both are reversible with distinct operands, they
    agree on every basis state, and the candidate has no more Toffolis. -/
def revCheck (blk cand : List (QGate n)) : Bool :=
  (blk ++ cand).all (fun g => (trait g).distinct) &&
    decide (∀ s : Fin n → Bool, (revRun blk s).isSome = true ∧ revRun cand s = revRun blk s) &&
    decide ((Res.ofStmts cand).tof ≤ (Res.ofStmts blk).tof)

/-- A block replaced by the candidate of the oracle when the check accepts it. -/
def emitRev (cand : List (QGate n) → Option (List (QGate n))) (blk : List (QGate n)) :
    List (QGate n) :=
  match cand blk with
  | some c => if revCheck blk c then c else blk
  | none => blk

/-- A swap by two Toffoli-free forms is accepted; a wrong candidate is rejected. -/
example : revCheck (n := 3) [.ccx 0 1 2, .cx 0 1, .ccx 0 1 2] [.cx 0 1] = false ∧
    revCheck (n := 3) [.ccx 0 1 2, .x 2, .ccx 0 1 2] [.x 2] = true := by
  decide +kernel

/-- The two CNOT forms of a swap agree. -/
example : revCheck (n := 2) [.swap 0 1] [.cx 0 1, .cx 1 0, .cx 0 1] = true := by
  decide +kernel

/-! ## Basis indices of bit states -/

/-- The bit `0` or `1` of a Boolean. -/
def boolBit (b : Bool) : Fin 2 := if b then 1 else 0

/-- The basis index of a bit state, wire `0` most significant. -/
def stateIdx (s : Fin n → Bool) : Fin (2 ^ n) :=
  (bitEquiv n).symm fun q => boolBit (s q)

/-- Qubit `q` of `stateIdx s` is the bit of wire `q`. -/
theorem gbit_stateIdx (s : Fin n → Bool) (q : Fin n) :
    gbit n q (stateIdx s).val = boolBit (s q) :=
  gbit_bitEquiv_symm _ q

/-- Every basis index is the index of a bit state. -/
theorem exists_stateIdx (c : Fin (2 ^ n)) : ∃ s : Fin n → Bool, stateIdx s = c := by
  refine ⟨fun q => decide (bitEquiv n c q = 1), ?_⟩
  have h : ∀ q, boolBit (decide (bitEquiv n c q = 1)) = bitEquiv n c q := by
    intro q
    generalize bitEquiv n c q = u
    fin_cases u <;> simp [boolBit]
  rw [stateIdx]
  simp only [h]
  exact (bitEquiv n).symm_apply_apply c

/-- `boolBit` sends `!=` to addition in `Fin 2`. -/
theorem boolBit_bne (x y : Bool) : boolBit (x != y) = boolBit x + boolBit y := by
  cases x <;> cases y <;> decide

/-- A matrix whose column `c` is the basis vector `d` maps `|c⟩` to `|d⟩`. -/
theorem mulVec_single_of_col {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {c d : Fin (2 ^ n)}
    (h : ∀ r, M r c = if r = d then 1 else 0) :
    M *ᵥ Pi.single c 1 = Pi.single d 1 := by
  funext r
  rw [Matrix.mulVec_single_one]
  change M r c = _
  rw [h, Pi.single_apply]

/-- Two matrices that agree on every basis vector are equal. -/
theorem matrix_eq_of_mulVec_single {M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ s : Fin n → Bool, M *ᵥ Pi.single (stateIdx s) 1 = N *ᵥ Pi.single (stateIdx s) 1) :
    M = N := by
  ext r c
  obtain ⟨s, rfl⟩ := exists_stateIdx c
  have := congrFun (h s) r
  simpa [Matrix.mulVec_single_one] using this

/-! ## One gate on a basis state -/

/-- `X` on qubit `q` flips wire `q` of a basis state. -/
theorem embedGate1_pauliX_mulVec_single (q : Fin n) (s : Fin n → Bool) :
    embedGate1 n q pauliX *ᵥ Pi.single (stateIdx s) 1
      = Pi.single (stateIdx (Function.update s q (!s q))) 1 := by
  apply mulVec_single_of_col
  intro r
  rw [embedGate1_apply, gbit_stateIdx]
  by_cases hr : r = stateIdx (Function.update s q (!s q))
  · subst hr
    have hm : Match n q (stateIdx (Function.update s q (!s q))).val (stateIdx s).val := by
      rw [match_iff_gbit]
      intro k hk
      rw [gbit_stateIdx, gbit_stateIdx, Function.update_of_ne hk]
    simp only [hm, ↓reduceIte, gbit_stateIdx, Function.update_self]
    cases s q <;> simp [pauliX, boolBit]
  · simp only [hr, ↓reduceIte]
    split_ifs with hm
    · have hq : gbit n q r.val = boolBit (s q) := by
        by_contra hne
        apply hr
        apply eq_of_gbit
        intro k
        rw [gbit_stateIdx]
        by_cases hk : k = q
        · subst hk
          rw [Function.update_self]
          revert hne
          generalize gbit n k r.val = u
          cases s k <;> fin_cases u <;> simp [boolBit]
        · rw [Function.update_of_ne hk, ← gbit_stateIdx s k]
          exact (match_iff_gbit q r _).mp hm k hk
      rw [hq]
      cases s q <;> simp [pauliX, boolBit]
    · rfl

/-- The entry of `cnot` at the indices of the bit pairs `(u, v)` and `(u', v')`. -/
theorem cnot_entry (u v u' v' : Fin 2) (h₁ : u.val * 2 + v.val < 4)
    (h₂ : u'.val * 2 + v'.val < 4) :
    cnot ⟨u.val * 2 + v.val, h₁⟩ ⟨u'.val * 2 + v'.val, h₂⟩
      = if u = u' ∧ v = v' + u' then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;> simp [cnot]

/-- `CNOT` with control `a` and target `b` adds wire `a` to wire `b` of a basis state. -/
theorem embedGate2_cnot_mulVec_single {a b : Fin n} (hab : a ≠ b) (s : Fin n → Bool) :
    embedGate2 n a b cnot hab *ᵥ Pi.single (stateIdx s) 1
      = Pi.single (stateIdx (Function.update s b (s b != s a))) 1 := by
  apply mulVec_single_of_col
  intro r
  rw [embedGate2_apply hab]
  simp only [idx4]
  by_cases hr : r = stateIdx (Function.update s b (s b != s a))
  · subst hr
    have hm : Match2 n a b (stateIdx (Function.update s b (s b != s a))).val
        (stateIdx s).val := by
      rw [match2_iff_gbit]
      intro k _ hkb
      rw [gbit_stateIdx, gbit_stateIdx, Function.update_of_ne hkb]
    simp [hm, cnot_entry, gbit_stateIdx, Function.update_self, Function.update_of_ne hab,
      boolBit_bne]
  · simp only [hr, ↓reduceIte]
    split_ifs with hm
    · have hne : ¬ (gbit n a r.val = boolBit (s a) ∧
          gbit n b r.val = boolBit (s b != s a)) := by
        rintro ⟨h1, h2⟩
        apply hr
        apply eq_of_gbit
        intro k
        rw [gbit_stateIdx]
        by_cases hkb : k = b
        · subst hkb
          rw [Function.update_self, h2]
        · rw [Function.update_of_ne hkb]
          by_cases hka : k = a
          · subst hka
            exact h1
          · rw [← gbit_stateIdx s k]
            exact (match2_iff_gbit a b r _).mp hm k hka hkb
      rw [cnot_entry, ite_eq_right_iff, gbit_stateIdx, gbit_stateIdx]
      rintro ⟨h1, h2⟩
      exact absurd ⟨h1, h2.trans (boolBit_bne _ _).symm⟩ hne
    · rfl

/-- A single-qubit operator without off-diagonal entries scales a basis state by its diagonal
    entry at the bit of the qubit. -/
theorem embedGate1_diag_mulVec_single (q : Fin n) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ∀ u v, u ≠ v → P u v = 0) (s : Fin n → Bool) :
    embedGate1 n q P *ᵥ Pi.single (stateIdx s) 1
      = P (boolBit (s q)) (boolBit (s q)) • Pi.single (stateIdx s) 1 := by
  funext r
  rw [Matrix.mulVec_single_one]
  change embedGate1 n q P r (stateIdx s) = _
  rw [embedGate1_apply, gbit_stateIdx, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hr : r = stateIdx s
  · subst hr
    have hm : Match n q (stateIdx s).val (stateIdx s).val :=
      (match_iff_gbit q _ _).mpr fun _ _ => rfl
    simp only [hm, ↓reduceIte, gbit_stateIdx, mul_one]
  · simp only [hr, ↓reduceIte, mul_zero]
    split_ifs with hm
    · apply hP
      intro h
      apply hr
      apply eq_of_gbit
      intro k
      by_cases hk : k = q
      · subst hk
        rw [h, gbit_stateIdx]
      · exact (match_iff_gbit q r _).mp hm k hk
    · rfl

/-- A matrix controlled on qubit `x` applies its action on a basis state whose wire `x` is
    set, when that action keeps wire `x`, and fixes a basis state whose wire `x` is clear. -/
theorem ctrlMatrix_mulVec_single {x : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {s s' : Fin n → Bool} (hM : M *ᵥ Pi.single (stateIdx s) 1 = Pi.single (stateIdx s') 1)
    (hs : s' x = s x) :
    ctrlMatrix x M *ᵥ Pi.single (stateIdx s) 1
      = if s x then Pi.single (stateIdx s') 1 else Pi.single (stateIdx s) 1 := by
  have h0 : ∀ u v : Fin 2, u ≠ v → proj0 u v = 0 := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [proj0]
  have h1 : ∀ u v : Fin 2, u ≠ v → proj1 u v = 0 := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [proj1]
  rw [ctrlMatrix, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hM,
    embedGate1_diag_mulVec_single x h0, embedGate1_diag_mulVec_single x h1, hs]
  cases s x <;> simp [proj0, proj1, boolBit]

/-- The seven-`T` Toffoli list adds the product of wires `a` and `b` to wire `t`. -/
theorem listMatrix_ccxGates_mulVec_single {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) (s : Fin n → Bool) :
    listMatrix (ccxGates a b t) *ᵥ Pi.single (stateIdx s) 1
      = Pi.single (stateIdx (Function.update s t (s t != (s a && s b)))) 1 := by
  rw [listMatrix_ccxGates hab hat hbt,
    ctrlMatrix_mulVec_single (embedGate2_cnot_mulVec_single hbt s)
      (Function.update_of_ne hat _ _)]
  cases h : s a <;> simp

/-- A `CNOT` with distinct wires adds wire `c` to wire `t` of a basis state. -/
theorem gateEmbedding_cnot_mulVec_single {c t : Fin n} (hct : c ≠ t) (s : Fin n → Bool) :
    gateEmbedding (Gate.CNOT c t) *ᵥ Pi.single (stateIdx s) 1
      = Pi.single (stateIdx (Function.update s t (s t != s c))) 1 := by
  simpa [gateEmbedding, hct] using embedGate2_cnot_mulVec_single hct s

/-- The lowered list of a reversible statement with distinct operands maps the basis vector of
    a bit state to the basis vector of its image. -/
theorem listMatrix_lowerQ_mulVec_single {g : QGate n} (hd : (trait g).distinct = true)
    {s s' : Fin n → Bool} (h : revAct g s = some s') :
    listMatrix (lowerQ g) *ᵥ Pi.single (stateIdx s) 1 = Pi.single (stateIdx s') 1 := by
  cases g <;> simp only [revAct, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · rw [lowerQ, listMatrix_cons, listMatrix_nil, one_mul]
    exact embedGate1_pauliX_mulVec_single _ _
  · rename_i c t
    have hct : c ≠ t := by simpa [trait, positions] using hd
    rw [lowerQ, listMatrix_cons, listMatrix_nil, one_mul]
    exact gateEmbedding_cnot_mulVec_single hct s
  · rename_i a b
    have hab : a ≠ b := by simpa [trait, positions] using hd
    have hs : Function.update (Function.update s a (s b)) b (s a)
        = Function.update (Function.update (Function.update s b (s b != s a)) a
          (s a != (s b != s a))) b ((s b != s a) != (s a != (s b != s a))) := by
      cases ha : s a <;> cases hb : s b <;> grind [Function.update]
    rw [lowerQ, swapCnotGates, hs]
    simp only [listMatrix_cons, listMatrix_nil, one_mul, ← Matrix.mulVec_mulVec,
      gateEmbedding_cnot_mulVec_single hab, gateEmbedding_cnot_mulVec_single hab.symm,
      Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm]
  · rename_i a b t
    have h3 : a ≠ b ∧ a ≠ t ∧ b ≠ t := by
      simp only [trait, positions, List.nodup_cons] at hd
      grind
    rw [lowerQ]
    exact listMatrix_ccxGates_mulVec_single h3.1 h3.2.1 h3.2.2 s

/-- The lowered list of a run with distinct operands maps the basis vector of a bit state to
    the basis vector of its image. -/
theorem listMatrix_flatMap_lowerQ_mulVec_single {l : List (QGate n)}
    (hd : ∀ g ∈ l, (trait g).distinct = true) {s s' : Fin n → Bool}
    (h : revRun l s = some s') :
    listMatrix (l.flatMap lowerQ) *ᵥ Pi.single (stateIdx s) 1 = Pi.single (stateIdx s') 1 := by
  induction l generalizing s with
  | nil =>
    obtain rfl : s = s' := by simpa [revRun] using h
    rw [List.flatMap_nil, listMatrix_nil, Matrix.one_mulVec]
  | cons g l ih =>
    cases hg : revAct g s with
    | none => simp [revRun, hg] at h
    | some s₁ =>
      rw [revRun, List.foldlM_cons, hg] at h
      rw [List.flatMap_cons, listMatrix_append, ← Matrix.mulVec_mulVec,
        listMatrix_lowerQ_mulVec_single (hd g (by simp)) hg]
      exact ih (fun g' hg' => hd g' (by simp [hg'])) h

/-- An accepted candidate has the matrix of the block. -/
theorem revCheck_sound {blk cand : List (QGate n)} (h : revCheck blk cand = true) :
    listMatrix (cand.flatMap lowerQ) = listMatrix (blk.flatMap lowerQ) := by
  simp only [revCheck, Bool.and_eq_true, List.all_eq_true, List.mem_append, decide_eq_true_eq]
    at h
  obtain ⟨⟨hd, hag⟩, -⟩ := h
  apply matrix_eq_of_mulVec_single
  intro s
  obtain ⟨hs, hc⟩ := hag s
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hs
  rw [listMatrix_flatMap_lowerQ_mulVec_single (fun g hg => hd g (Or.inr hg)) (hc.trans hs'),
    listMatrix_flatMap_lowerQ_mulVec_single (fun g hg => hd g (Or.inl hg)) hs']

/-- For every oracle, the emitted run has the matrix of the block. -/
theorem emitRev_matrix (cand : List (QGate n) → Option (List (QGate n))) (blk : List (QGate n)) :
    listMatrix ((emitRev cand blk).flatMap lowerQ) = listMatrix (blk.flatMap lowerQ) := by
  unfold emitRev
  split
  · split
    · exact revCheck_sound ‹_›
    · rfl
  · rfl

end CatCrypt.Quantum.Dialect
