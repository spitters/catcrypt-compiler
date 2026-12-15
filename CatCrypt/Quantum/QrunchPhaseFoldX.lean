/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrunchPhaseFold

/-!
# Phase folding at exact angles, through `X`, `Y` and `CZ`

`PhasePolyQ.absorb` carries a rotation backwards as the phase diagonal of a parity and stops at
an `X`, `Y` or `CZ` on a wire of the parity; its reader `isRzGateQ` reads an `RzQ` only at
a rational multiple of `π`. `absorbX` carries an angle `a + b·π` (`PiLin`), passes `CZ` and
the real-angle `Rz` (both diagonal) and passes an `X` or `Y` on a wire of the parity with the
angle negated. Passing an `X` costs a global phase: `D_p(θ) X_q = e^{iθ} X_q D_p(-θ)` for
`q ∈ p` (`phaseDiag_mul_embedGate1_flip`). The phase is returned beside the gate list.

## Main definitions

* `rotAngle` — the wire and exact angle of a diagonal rotation.
* `absorbX` — a rotation carried backwards and merged, with the global phase it costs.
* `foldPhasesX` — phase folding on a gate list, with its global phase.
* `foldStageX` — a stage behind the fold, the merged rotations emitted as `Z`, `S`, `T` gates.

## Main statements

* `phaseDiag_mul_embedGate1_flip` — an anti-diagonal one-qubit gate on a wire of the parity
  negates the angle of the phase diagonal, at the cost of a global phase.
* `revU_absorbX` — absorbing multiplies by the phase diagonal, up to the returned phase.
* `listMatrix_foldPhasesX` — phase folding keeps the matrix up to the returned phase.
* `filter_notRot_foldPhasesX`, `cnotCount_foldPhasesX` — phase folding changes diagonal
  rotations only, and keeps the CNOT count.
* `stageBound_foldStageX` — a stage keeps its bound behind the fold.
* `filter_notRot_emitRotsQ_foldPhasesX`, `cnotCount_emitRotsQ_foldPhasesX` — the same for the
  stage input.
* `angleTCost_add_le`, `tCostG_foldPhasesX`, `tCostG_emitRotsQ_foldPhasesX` — the T-cost of
  angles is subadditive, so phase folding and the emission do not raise the T-cost.

## References

* Nam, Ross, Su, Childs, Maslov — Automated optimization of large quantum circuits with
  continuous parameters, npj Quantum Information, 2018 (rotation merging with NOT propagation)
* Amy, Maslov, Mosca — Polynomial-time T-depth optimization of Clifford+T circuits via matroid
  partitioning, IEEE Trans. on CAD, 2014
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons)
open CatCrypt.Quantum.Optimization.RotationMergingV2
open CatCrypt.Quantum.Optimization.RotationMerging
open CatCrypt.Quantum.Optimization.PhasePolyExtract
open CatCrypt.Quantum.Optimization.ZXBridge
open CatCrypt.Quantum.Optimization.PhasePolySemantics
open CatCrypt.Quantum.Optimization.PhasePolyQ
open CatCrypt.Quantum.Optimization.DisjointCommute
open CatCrypt.Quantum.Optimization.PhasePolynomial (Parity)
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits)
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount isCNOT)
open CatCrypt.Quantum.QrunchPhaseFold (notRot notRot_of_isCNOT cnotCount_filter_notRot
  filter_notRot_emitRotsQ)
open CatCrypt.Quantum.Optimization.ResynthLevel (Resynth gateTCostG tCostG tCostG_nil tCostG_cons
  tCostG_append)
open CatCrypt.Quantum.QrunchRound (StageBound)
open CatCrypt.Quantum.Dialect (angleTCost angleTCost_eq angleTCost_neg)

namespace CatCrypt.Quantum.QrunchPhaseFoldX

variable {n : ℕ}

/-! ## An anti-diagonal gate on a wire of the parity -/

/-- Flipping the bit of a wire of the parity adds one to the parity form. -/
theorem parityForm_eq_add_one {p : Parity n} {q : Fin n} (hp : p q = true) {x y : ℕ}
    (hM : Match n q x y) (hb : gbit n q x ≠ gbit n q y) :
    parityForm p x = parityForm p y + 1 := by
  have hoff : ∀ i, i ≠ q → bitZ n i x = bitZ n i y := by
    intro i hi
    rw [bitZ, bitZ, gbit_eq_of_match hi hM]
  have hq : bitZ n q x = bitZ n q y + 1 := by
    unfold bitZ
    revert hb
    generalize gbit n q x = u
    generalize gbit n q y = v
    intro hb
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl hb | decide
  unfold parityForm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  have hrest : ∑ i ∈ Finset.univ.erase q, (if p i then bitZ n i x else 0) =
      ∑ i ∈ Finset.univ.erase q, (if p i then bitZ n i y else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hoff i (Finset.ne_of_mem_erase hi)]
  simp only [hrest, hp, ite_true, hq]
  ring

/-- **An anti-diagonal one-qubit gate on a wire of the parity negates the angle**:
`D_p(θ) G_q = e^{iθ} G_q D_p(-θ)` when `G` has zero diagonal and `q` is a wire of `p`. -/
theorem phaseDiag_mul_embedGate1_flip {p : Parity n} {q : Fin n} (hp : p q = true)
    {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ b, G b b = 0) (θ : ℝ) :
    phaseDiag p θ * embedGate1 n q G =
      Complex.exp (Complex.I * (θ : ℂ)) • (embedGate1 n q G * phaseDiag p (-θ)) := by
  ext x y
  simp only [phaseDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hz : embedGate1 n q G x y = 0
  · simp [hz]
  · have hfl : Match n q x.val y.val ∧ gbit n q x.val ≠ gbit n q y.val := by
      rw [embedGate1_apply] at hz
      split_ifs at hz with hM
      · exact ⟨hM, fun he => hz (by rw [he]; exact hG _)⟩
      · exact absurd rfl hz
    rw [parityForm_eq_add_one hp hfl.1 hfl.2]
    generalize parityForm p y.val = f
    rcases (show f = 0 ∨ f = 1 by revert f; decide) with rfl | rfl
    · rw [zero_add, ZMod.val_one, ZMod.val_zero]
      simp
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl, ZMod.val_zero, ZMod.val_one]
      simp only [Nat.cast_zero, mul_zero, Complex.exp_zero, one_mul, Nat.cast_one, mul_one,
        Complex.ofReal_neg, mul_neg]
      rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- `pauliX` has zero diagonal. -/
theorem pauliX_diag (b : Fin 2) : pauliX b b = 0 := by
  fin_cases b <;> simp [pauliX]

/-- `pauliY` has zero diagonal. -/
theorem pauliY_diag (b : Fin 2) : pauliY b b = 0 := by
  fin_cases b <;> simp [pauliY]

/-- A `CZ` commutes with every phase diagonal. -/
theorem gateEmbedding_CZ_comm_phaseDiag (i j : Fin n) (p : Parity n) (θ : ℝ) :
    gateEmbedding (Gate.CZ i j) * phaseDiag p θ = phaseDiag p θ * gateEmbedding (Gate.CZ i j) := by
  by_cases hij : i = j
  · simp [gateEmbedding, hij]
  · have hcz : Optimization.MixedCommute.IsDiagonal czGate := by
      intro r c hrc; fin_cases r <;> fin_cases c <;> simp_all [czGate]
    simp only [gateEmbedding, dite_eq_right hij]
    exact Optimization.MixedCommute.isDiagonal_mul_comm
      (Optimization.MixedCommute.embedGate2_isDiagonal hij hcz) (phaseDiag_isDiagonal p θ)

/-! ## Reading a rotation at an exact angle -/

/-- The wire and exact angle of a diagonal rotation `T`, `T†`, `S`, `Z`, `RzQ`. -/
def rotAngle : Gate n → Option (Fin n × PiLin)
  | .T i => some (i, PiLin.ofPi (1 / 4))
  | .Tdg i => some (i, PiLin.ofPi (-(1 / 4)))
  | .S i => some (i, PiLin.ofPi (1 / 2))
  | .Z i => some (i, PiLin.ofPi 1)
  | .RzQ i a => some (i, a)
  | _ => none

/-- A gate read by `rotAngle` is the phase diagonal of its wire at its angle. -/
theorem gateEmbedding_of_rotAngle {g : Gate n} {q : Fin n} {b : PiLin}
    (h : rotAngle g = some (q, b)) :
    gateEmbedding g = phaseDiag (singletonParity q) b.toReal := by
  cases g <;> simp only [rotAngle, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    rw [isRzGate_gateEmbedding rfl, rz_embed_eq_phaseDiag] <;>
    simp only [PiLin.toReal_ofPi] <;> push_cast <;> ring_nf

/-- A gate read by `rotAngle` is a diagonal rotation. -/
theorem notRot_of_rotAngle {g : Gate n} {q : Fin n} {b : PiLin}
    (h : rotAngle g = some (q, b)) : notRot g = false := by
  cases g <;> simp_all [rotAngle, notRot, rotWire]

/-! ## Absorbing a rotation -/

/-- Carry a rotation by `a` on the parity `p` backwards through a gate list stored most recent
first and merge it into the first rotation whose wire is the parity; the second component is
the global phase of the result. `none` when the walk meets a gate it cannot pass. -/
def absorbX (p : Parity n) (a : PiLin) : List (Gate n) → Option (List (Gate n) × PiLin)
  | [] => none
  | g :: rest =>
    match rotAngle g with
    | some (q, b) =>
      if isSingletonAt p q then some (Gate.RzQ q (b + a) :: rest, 0)
      else (absorbX p a rest).map fun r => (g :: r.1, r.2)
    | none =>
      match g with
      | .CNOT c t =>
        if c = t then (absorbX p a rest).map fun r => (g :: r.1, r.2)
        else (absorbX (cnotParity p c t) a rest).map fun r => (g :: r.1, r.2)
      | .CZ _ _ | .Rz _ _ => (absorbX p a rest).map fun r => (g :: r.1, r.2)
      | .X q | .Y q =>
        if p q then (absorbX p (-a) rest).map fun r => (g :: r.1, r.2 + a)
        else (absorbX p a rest).map fun r => (g :: r.1, r.2)
      | _ =>
        if (targetQubits g).all (fun q => !p q) then
          (absorbX p a rest).map fun r => (g :: r.1, r.2)
        else none

/-- Passing an anti-diagonal gate on a wire of the parity negates the angle and adds it to the
phase. -/
theorem revU_cons_flip {g : Gate n} {p : Parity n} {q : Fin n} (hp : p q = true)
    {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ b, G b b = 0)
    (hgE : gateEmbedding g = embedGate1 n q G)
    {a φ : PiLin} {r rest : List (Gate n)}
    (hr : revU r = Complex.exp (-(Complex.I * (φ.toReal : ℂ))) •
      (phaseDiag p (-a).toReal * revU rest)) :
    revU (g :: r) = Complex.exp (-(Complex.I * ((φ + a).toReal : ℂ))) •
      (phaseDiag p a.toReal * revU (g :: rest)) := by
  rw [PiLin.toReal_neg] at hr
  rw [revU_cons, revU_cons, hr, hgE, ← mul_assoc (phaseDiag p a.toReal),
    phaseDiag_mul_embedGate1_flip hp hG, Matrix.mul_smul, smul_mul_assoc, smul_smul, mul_assoc,
    ← Complex.exp_add, PiLin.toReal_add]
  congr 2
  push_cast
  ring

/-- **Absorbing multiplies by the phase diagonal, up to the returned phase.** -/
theorem revU_absorbX (acc : List (Gate n)) (p : Parity n) (a : PiLin)
    (acc' : List (Gate n)) (φ : PiLin) (h : absorbX p a acc = some (acc', φ)) :
    revU acc' = Complex.exp (-(Complex.I * (φ.toReal : ℂ))) •
      (phaseDiag p a.toReal * revU acc) := by
  induction acc generalizing p a acc' φ with
  | nil => simp [absorbX] at h
  | cons g rest ih =>
    have hpass : ∀ (r : List (Gate n) × PiLin), absorbX p a rest = some r →
        acc' = g :: r.1 → φ = r.2 →
        gateEmbedding g * phaseDiag p a.toReal = phaseDiag p a.toReal * gateEmbedding g →
        revU acc' = Complex.exp (-(Complex.I * (φ.toReal : ℂ))) •
          (phaseDiag p a.toReal * revU (g :: rest)) := by
      intro r hr hacc hφ hcomm
      subst hacc hφ
      rw [revU_cons, revU_cons, ih p a r.1 r.2 hr, Matrix.mul_smul, ← mul_assoc, hcomm,
        mul_assoc]
    have hmap : ∀ (p' : Parity n) (a' : PiLin),
        Option.map (fun r => (g :: r.1, r.2)) (absorbX p' a' rest) = some (acc', φ) →
        ∃ r : List (Gate n) × PiLin, absorbX p' a' rest = some r ∧ acc' = g :: r.1 ∧ φ = r.2 := by
      intro p' a' h'
      obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h'
      simp only [Prod.mk.injEq] at he
      exact ⟨r, hr, he.1.symm, he.2.symm⟩
    simp only [absorbX] at h
    split at h
    · next q b hrot =>
      have hg := gateEmbedding_of_rotAngle hrot
      split at h
      · next hs =>
        rw [eq_singletonParity hs]
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [revU_cons, revU_cons, hg, ← mul_assoc, phaseDiag_mul, PiLin.toReal_zero,
          Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul,
          show gateEmbedding (Gate.RzQ q (b + a)) = embedGate1 n q (rzGate (b + a).toReal) from rfl,
          rz_embed_eq_phaseDiag, PiLin.toReal_add, add_comm]
      · obtain ⟨r, hr, h1, h2⟩ := hmap p a h
        exact hpass r hr h1 h2 (by rw [hg, phaseDiag_comm])
    · split at h
      · next c t =>
        split at h
        · next hct =>
          subst hct
          obtain ⟨r, hr, h1, h2⟩ := hmap p a h
          exact hpass r hr h1 h2 (by simp [gateEmbedding])
        · next hct =>
          obtain ⟨r, hr, rfl, rfl⟩ := hmap _ a h
          rw [revU_cons, revU_cons, ih _ a r.1 r.2 hr, Matrix.mul_smul, ← mul_assoc,
            gateEmbedding_cnot_ne hct, cnot_mul_phaseDiag hct, cnotParity_cnotParity hct, mul_assoc]
      · obtain ⟨r, hr, h1, h2⟩ := hmap p a h
        exact hpass r hr h1 h2 (gateEmbedding_CZ_comm_phaseDiag _ _ p _)
      · next _ i θ _ =>
        obtain ⟨r, hr, h1, h2⟩ := hmap p a h
        obtain ⟨θ', hθ⟩ := gateEmbedding_of_rotWire (g := Gate.Rz i θ) rfl
        exact hpass r hr h1 h2 (by rw [hθ, phaseDiag_comm])
      · next q =>
        split at h
        · next hpq =>
          obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact revU_cons_flip hpq pauliX_diag rfl (ih p (-a) r.1 r.2 hr)
        · next hpq =>
          obtain ⟨r, hr, h1, h2⟩ := hmap p a h
          exact hpass r hr h1 h2 (gateEmbedding_comm_phaseDiag (by simp [targetQubits, hpq]) _)
      · next q =>
        split at h
        · next hpq =>
          obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact revU_cons_flip hpq pauliY_diag rfl (ih p (-a) r.1 r.2 hr)
        · next hpq =>
          obtain ⟨r, hr, h1, h2⟩ := hmap p a h
          exact hpass r hr h1 h2 (gateEmbedding_comm_phaseDiag (by simp [targetQubits, hpq]) _)
      · split at h
        · next hdis =>
          obtain ⟨r, hr, h1, h2⟩ := hmap p a h
          exact hpass r hr h1 h2 (gateEmbedding_comm_phaseDiag hdis _)
        · simp at h

/-! ## The fold -/

/-- One step of the fold on the gates stored most recent first and the phase so far. -/
def foldStepX (s : List (Gate n) × PiLin) (g : Gate n) : List (Gate n) × PiLin :=
  match rotAngle g with
  | some (q, a) =>
    match absorbX (singletonParity q) a s.1 with
    | some r => (r.1, s.2 + r.2)
    | none => (g :: s.1, s.2)
  | none => (g :: s.1, s.2)

/-- `absorbX` with the parity carried as a bit set (`bitsParity`): each step reads a bit, where
`absorbX` evaluates a chain of `cnotParity` closures whose cost doubles with every `CNOT` passed
whose control is read. -/
def absorbXBits (r : ℕ) (a : PiLin) : List (Gate n) → Option (List (Gate n) × PiLin)
  | [] => none
  | g :: rest =>
    match rotAngle g with
    | some (q, b) =>
      if isSingletonAt (bitsParity r) q then some (Gate.RzQ q (b + a) :: rest, 0)
      else (absorbXBits r a rest).map fun r' => (g :: r'.1, r'.2)
    | none =>
      match g with
      | .CNOT c t =>
        if c = t then (absorbXBits r a rest).map fun r' => (g :: r'.1, r'.2)
        else (absorbXBits (cnotBits r c t) a rest).map fun r' => (g :: r'.1, r'.2)
      | .CZ _ _ | .Rz _ _ => (absorbXBits r a rest).map fun r' => (g :: r'.1, r'.2)
      | .X q | .Y q =>
        if bitsParity r q then (absorbXBits r (-a) rest).map fun r' => (g :: r'.1, r'.2 + a)
        else (absorbXBits r a rest).map fun r' => (g :: r'.1, r'.2)
      | _ =>
        if (targetQubits g).all (fun q => !bitsParity r q) then
          (absorbXBits r a rest).map fun r' => (g :: r'.1, r'.2)
        else none

/-- **The bit-set walk is `absorbX`.** -/
theorem absorbXBits_eq (acc : List (Gate n)) (r : ℕ) (a : PiLin) :
    absorbXBits r a acc = absorbX (bitsParity r) a acc := by
  induction acc generalizing r a with
  | nil => rfl
  | cons g rest ih => simp only [absorbXBits, absorbX, ih, bitsParity_cnotBits]

/-- `foldStepX` with the walk on the bit-set parity of the rotation's wire. -/
def foldStepXBits (s : List (Gate n) × PiLin) (g : Gate n) : List (Gate n) × PiLin :=
  match rotAngle g with
  | some (q, a) =>
    match absorbXBits (2 ^ q.val) a s.1 with
    | some r => (r.1, s.2 + r.2)
    | none => (g :: s.1, s.2)
  | none => (g :: s.1, s.2)

/-- The compiled fold step walks on bit sets: `foldStepX` is `foldStepXBits`. -/
@[csimp]
theorem foldStepX_eq_foldStepXBits : @foldStepX = @foldStepXBits := by
  funext n s g
  simp only [foldStepX, foldStepXBits, absorbXBits_eq, bitsParity_two_pow]

/-- Phase folding on a gate list, with its global phase. -/
def foldPhasesX (gs : List (Gate n)) : List (Gate n) × PiLin :=
  let s := gs.foldl foldStepX ([], 0)
  (s.1.reverse, s.2)

/-- One step of the fold multiplies by the gate, the phase carried beside the list. -/
theorem revU_foldStepX (s : List (Gate n) × PiLin) (g : Gate n) :
    Complex.exp (Complex.I * ((foldStepX s g).2.toReal : ℂ)) • revU (foldStepX s g).1 =
      gateEmbedding g * (Complex.exp (Complex.I * (s.2.toReal : ℂ)) • revU s.1) := by
  unfold foldStepX
  split
  · next q a hg =>
    split
    · rename_i r hr
      dsimp only
      rw [revU_absorbX _ _ _ _ _ hr, ← gateEmbedding_of_rotAngle hg, smul_smul, Matrix.mul_smul,
        PiLin.toReal_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · dsimp only
      rw [revU_cons, Matrix.mul_smul]
  · dsimp only
    rw [revU_cons, Matrix.mul_smul]

/-- The fold multiplies by the matrix of the gate list, the phase carried beside the list. -/
theorem revU_foldl_foldStepX (gs : List (Gate n)) (s : List (Gate n) × PiLin) :
    Complex.exp (Complex.I * ((gs.foldl foldStepX s).2.toReal : ℂ)) •
        revU (gs.foldl foldStepX s).1 =
      listMatrix gs * (Complex.exp (Complex.I * (s.2.toReal : ℂ)) • revU s.1) := by
  induction gs generalizing s with
  | nil => simp [listMatrix_nil]
  | cons g gs ih =>
    rw [List.foldl_cons, ih, revU_foldStepX, listMatrix_cons, mul_assoc]

/-- **Phase folding keeps the matrix up to its phase.** -/
theorem listMatrix_foldPhasesX (gs : List (Gate n)) :
    listMatrix (foldPhasesX gs).1 =
      Complex.exp (-(Complex.I * ((foldPhasesX gs).2.toReal : ℂ))) • listMatrix gs := by
  have h := revU_foldl_foldStepX gs ([], 0)
  simp only [PiLin.toReal_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    revU_nil, Matrix.mul_one] at h
  change revU (gs.foldl foldStepX ([], 0)).1 =
    Complex.exp (-(Complex.I * ((gs.foldl foldStepX ([], 0)).2.toReal : ℂ))) • listMatrix gs
  rw [← h, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

/-! ## The fold changes diagonal rotations only -/

/-- Absorbing a rotation keeps the gates that are not diagonal rotations. -/
theorem filter_notRot_absorbX (acc : List (Gate n)) (p : Parity n) (a : PiLin)
    (acc' : List (Gate n)) (φ : PiLin) (h : absorbX p a acc = some (acc', φ)) :
    acc'.filter notRot = acc.filter notRot := by
  induction acc generalizing p a acc' φ with
  | nil => simp [absorbX] at h
  | cons g rest ih =>
    have key : ∀ (p' : Parity n) (a' : PiLin)
        (F : List (Gate n) × PiLin → List (Gate n) × PiLin), (∀ r, (F r).1 = g :: r.1) →
        Option.map F (absorbX p' a' rest) = some (acc', φ) →
        acc'.filter notRot = (g :: rest).filter notRot := by
      intro p' a' F hF h'
      obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h'
      have h1 : acc' = g :: r.1 := by rw [← hF r, he]
      rw [h1, List.filter_cons, List.filter_cons, ih p' a' r.1 r.2 hr]
    simp only [absorbX] at h
    split at h
    · next q b hrot =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [List.filter_cons_of_neg (by simp [notRot, rotWire]),
          List.filter_cons_of_neg (by simp [notRot_of_rotAngle hrot])]
      · exact key p a _ (fun _ => rfl) h
    · split at h <;> (try split at h) <;>
        first
          | exact key _ _ _ (fun _ => rfl) h
          | simp at h

/-- One step of the fold keeps the gates that are not diagonal rotations. -/
theorem filter_notRot_foldStepX (s : List (Gate n) × PiLin) (g : Gate n) :
    (foldStepX s g).1.filter notRot = (g :: s.1).filter notRot := by
  unfold foldStepX
  split
  · next q a hg =>
    split
    · next r hr =>
      rw [filter_notRot_absorbX _ _ _ _ _ hr,
        List.filter_cons_of_neg (by simp [notRot_of_rotAngle hg])]
    · rfl
  · rfl

/-- **Phase folding changes diagonal rotations only.** -/
theorem filter_notRot_foldPhasesX (gs : List (Gate n)) :
    (foldPhasesX gs).1.filter notRot = gs.filter notRot := by
  have key : ∀ (gs : List (Gate n)) (s : List (Gate n) × PiLin),
      (gs.foldl foldStepX s).1.filter notRot = (gs.reverse ++ s.1).filter notRot := by
    intro gs
    induction gs with
    | nil => intro s; rfl
    | cons g gs ih =>
      intro s
      rw [List.foldl_cons, ih, List.filter_append, filter_notRot_foldStepX]
      simp
  rw [foldPhasesX, List.filter_reverse, key]
  simp

/-- **Phase folding keeps the CNOT count.** -/
theorem cnotCount_foldPhasesX (gs : List (Gate n)) :
    cnotCount (foldPhasesX gs).1 = cnotCount gs := by
  rw [← cnotCount_filter_notRot, filter_notRot_foldPhasesX, cnotCount_filter_notRot]

/-! ## The stage behind the fold -/

/-- Phase folding keeps the gates that are not diagonal rotations, with its merged rotations
emitted as `Z`, `S`, `T` gates. -/
theorem filter_notRot_emitRotsQ_foldPhasesX (gs : List (Gate n)) :
    (emitRotsQ (foldPhasesX gs).1).filter notRot = gs.filter notRot := by
  rw [filter_notRot_emitRotsQ, filter_notRot_foldPhasesX]

/-- Phase folding keeps the CNOT count, with its merged rotations emitted as `Z`, `S`, `T`
gates. -/
theorem cnotCount_emitRotsQ_foldPhasesX (gs : List (Gate n)) :
    cnotCount (emitRotsQ (foldPhasesX gs).1) = cnotCount gs := by
  rw [← cnotCount_filter_notRot, filter_notRot_emitRotsQ_foldPhasesX, cnotCount_filter_notRot]

/-- A stage behind the fold: the stage runs on the folded gates, the merged rotations emitted as
`Z`, `S`, `T` gates where their angles are whole quarter turns (`emitRotsQ`), and the phase
of the fold enters as a payload of bound `0`. -/
def foldStageX (stage : Circuit n → Resynth n) (c : Circuit n) : Resynth n :=
  let f := foldPhasesX (circuitToList c)
  let r := stage (Circuit.ofList (emitRotsQ f.1))
  { r with kakPay := ((0 : Float), -f.2, (0 : ℚ)) :: r.kakPay }

/-- The output of a stage behind the fold is that of the stage on the folded gates (an unfolding
lemma of `foldStageX`). -/
theorem out_foldStageX (stage : Circuit n → Resynth n) (c : Circuit n) :
    (foldStageX stage c).out =
      (stage (Circuit.ofList (emitRotsQ (foldPhasesX (circuitToList c)).1))).out := rfl

/-- The phase of a stage behind the fold adds the negated phase of the fold. -/
theorem phase_foldStageX (stage : Circuit n → Resynth n) (c : Circuit n) :
    (foldStageX stage c).phase = -(foldPhasesX (circuitToList c)).2.toReal +
      (stage (Circuit.ofList (emitRotsQ (foldPhasesX (circuitToList c)).1))).phase := by
  simp [foldStageX, Resynth.phase, Resynth.payloads]

/-- The bound of a stage behind the fold is that of the stage on the folded gates. -/
theorem eps_foldStageX (stage : Circuit n → Resynth n) (c : Circuit n) :
    (foldStageX stage c).eps =
      (stage (Circuit.ofList (emitRotsQ (foldPhasesX (circuitToList c)).1))).eps := by
  simp [foldStageX, Resynth.eps, Resynth.payloads]

/-- The unitary of the folded gates is that of the circuit, up to the phase of the fold. -/
theorem circuitUnitary_emitRotsQ_foldPhasesX (c : Circuit n) :
    (Optimization.RoutingPerm.circuitUnitary
        (Circuit.ofList (emitRotsQ (foldPhasesX (circuitToList c)).1))).val =
      Complex.exp (-(Complex.I * ((foldPhasesX (circuitToList c)).2.toReal : ℂ))) •
        (Optimization.RoutingPerm.circuitUnitary c).val := by
  rw [emitRotsQ_circuitUnitary]
  change listMatrix _ = _
  rw [listMatrix_foldPhasesX, ← Optimization.MatrixSound.circuitUnitary_ofList_circuitToList c]
  rfl

/-- **A stage keeps its bound behind the fold.** -/
theorem stageBound_foldStageX {stage : Circuit n → Resynth n} (hS : StageBound stage) :
    StageBound (foldStageX stage) := by
  intro c
  have h := hS (Circuit.ofList (emitRotsQ (foldPhasesX (circuitToList c)).1))
  rw [circuitUnitary_emitRotsQ_foldPhasesX, smul_smul, ← Complex.exp_add] at h
  rw [out_foldStageX, phase_foldStageX, eps_foldStageX]
  convert h using 5
  push_cast
  ring

/-! ## The fold does not raise the T-cost -/

/-- The T-cost of a rotation `RzQ` is the T-cost of its angle. -/
theorem gateTCostG_RzQ (q : Fin n) (p : PiLin) : gateTCostG (Gate.RzQ q p) = angleTCost p := by
  rw [angleTCost_eq]
  simp only [gateTCostG, Optimization.TCountOpt.gateTCost]
  split <;> rfl

/-- The T-cost of a gate read by `rotAngle` is the T-cost of its angle. -/
theorem gateTCostG_of_rotAngle {g : Gate n} {q : Fin n} {b : PiLin}
    (h : rotAngle g = some (q, b)) : gateTCostG g = angleTCost b := by
  cases g <;> simp only [rotAngle, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    first
      | exact gateTCostG_RzQ _ _
      | (simp [gateTCostG, Optimization.TCountOpt.gateTCost, angleTCost]; done)
      | (simp [gateTCostG, Optimization.TCountOpt.gateTCost, angleTCost]; norm_num)

/-- The T-cost of an angle is at most `100`. -/
theorem angleTCost_le_hundred (p : PiLin) : angleTCost p ≤ 100 := by
  simp only [angleTCost]
  split_ifs <;> omega

/-- **The T-cost of angles is subadditive**: a merged rotation costs at most its two parts. -/
theorem angleTCost_add_le (a b : PiLin) : angleTCost (a + b) ≤ angleTCost a + angleTCost b := by
  by_cases ha : a.a = 0 ∧ (4 * a.b).den = 1
  · by_cases hb : b.a = 0 ∧ (4 * b.b).den = 1
    · have hk := Rat.intCast_num_of_den_eq_one ha.2
      have hm := Rat.intCast_num_of_den_eq_one hb.2
      generalize (4 * a.b).num = k at hk
      generalize (4 * b.b).num = m at hm
      have hs : 4 * (a + b).b = ((k + m : ℤ) : ℚ) := by
        rw [PiLin.add_b]; push_cast; linarith
      unfold angleTCost
      simp only [PiLin.add_a, ha.1, hb.1, hs, ← hk, ← hm, Rat.den_intCast, Rat.num_intCast,
        add_zero, true_and]
      split_ifs <;> omega
    · have h1 : angleTCost b = 100 := by simp only [angleTCost]; simp [hb]
      have := angleTCost_le_hundred (a + b)
      omega
  · have h1 : angleTCost a = 100 := by simp only [angleTCost]; simp [ha]
    have := angleTCost_le_hundred (a + b)
    omega

/-- Absorbing a rotation by `a` raises the T-cost of the list by at most that of `a`. -/
theorem tCostG_absorbX (acc : List (Gate n)) (p : Parity n) (a : PiLin)
    (acc' : List (Gate n)) (φ : PiLin) (h : absorbX p a acc = some (acc', φ)) :
    tCostG acc' ≤ tCostG acc + angleTCost a := by
  induction acc generalizing p a acc' φ with
  | nil => simp [absorbX] at h
  | cons g rest ih =>
    have key : ∀ (p' : Parity n) (a' : PiLin), angleTCost a' = angleTCost a →
        ∀ (F : List (Gate n) × PiLin → List (Gate n) × PiLin), (∀ r, (F r).1 = g :: r.1) →
        Option.map F (absorbX p' a' rest) = some (acc', φ) →
        tCostG acc' ≤ tCostG (g :: rest) + angleTCost a := by
      intro p' a' ha F hF h'
      obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h'
      have h1 : acc' = g :: r.1 := by rw [← hF r, he]
      have h2 := ih p' a' r.1 r.2 hr
      rw [h1, tCostG_cons, tCostG_cons]
      omega
    simp only [absorbX] at h
    split at h
    · next q b hrot =>
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [tCostG_cons, tCostG_cons, gateTCostG_RzQ, gateTCostG_of_rotAngle hrot]
        have := angleTCost_add_le b a
        omega
      · exact key p a rfl _ (fun _ => rfl) h
    · split at h <;> (try split at h) <;>
        first
          | exact key _ _ rfl _ (fun _ => rfl) h
          | exact key _ _ (angleTCost_neg a) _ (fun _ => rfl) h
          | simp at h

/-- One step of the fold does not raise the T-cost. -/
theorem tCostG_foldStepX (s : List (Gate n) × PiLin) (g : Gate n) :
    tCostG (foldStepX s g).1 ≤ tCostG (g :: s.1) := by
  unfold foldStepX
  split
  · next q a hg =>
    split
    · next r hr =>
      dsimp only
      rw [tCostG_cons, gateTCostG_of_rotAngle hg]
      have := tCostG_absorbX _ _ _ r.1 r.2 hr
      omega
    · exact le_rfl
  · exact le_rfl

/-- **Phase folding does not raise the T-cost.** -/
theorem tCostG_foldPhasesX (gs : List (Gate n)) : tCostG (foldPhasesX gs).1 ≤ tCostG gs := by
  have key : ∀ (gs : List (Gate n)) (s : List (Gate n) × PiLin),
      tCostG (gs.foldl foldStepX s).1 ≤ tCostG gs + tCostG s.1 := by
    intro gs
    induction gs with
    | nil => intro s; simp [tCostG_nil]
    | cons g gs ih =>
      intro s
      rw [List.foldl_cons]
      have h1 := ih (foldStepX s g)
      have h2 := tCostG_foldStepX s g
      rw [tCostG_cons] at h2 ⊢
      omega
  have hrev : ∀ l : List (Gate n), tCostG l.reverse = tCostG l := by
    intro l
    simp [tCostG, List.map_reverse, List.sum_reverse]
  have h := key gs ([], 0)
  rw [foldPhasesX, hrev]
  simpa [tCostG_nil] using h

/-- The T-cost of the gates of a rotation by `k` quarter turns is `1` when `k` is odd and `0`
when it is even. -/
theorem tCostG_quarterGates (q : Fin n) (k : ℤ) :
    tCostG (RzQGates.quarterGates q k) = (k % 8).toNat % 2 := by
  unfold RzQGates.quarterGates
  have hk : (k % 8).toNat < 8 := by omega
  generalize (k % 8).toNat = r at hk ⊢
  interval_cases r <;> simp [tCostG, gateTCostG, Optimization.TCountOpt.gateTCost]

/-- Emitting a rotation as `Z`, `S`, `T` gates does not raise its T-cost. -/
theorem tCostG_emitRotQ_le (g : Gate n) : tCostG (emitRotQ g) ≤ gateTCostG g := by
  cases g with
  | RzQ q a =>
    simp only [emitRotQ]
    split
    · next ha =>
      rw [gateTCostG_RzQ]
      unfold RzQGates.rzqGatesTotal RzQGates.rzqGates RzQGates.quarterTurns
      by_cases h4 : (4 * a.b).den = 1
      · have hc : angleTCost a = if (4 * a.b).num % 2 = 0 then 0 else 1 := by
          simp [angleTCost, ha, h4]
        simp only [h4, ite_true, Option.map_some, Option.getD_some]
        rw [tCostG_quarterGates, hc]
        split <;> omega
      · simp only [h4, ite_false, Option.map_none, Option.getD_none]
        rw [tCostG_cons, tCostG_nil, gateTCostG_RzQ]
        simp [angleTCost, ha, h4]
    · simp [tCostG]
  | _ => simp [emitRotQ, tCostG]

/-- Emitting the rotations as `Z`, `S`, `T` gates does not raise the T-cost. -/
theorem tCostG_emitRotsQ_le : ∀ gs : List (Gate n), tCostG (emitRotsQ gs) ≤ tCostG gs
  | [] => le_rfl
  | g :: gs => by
    rw [emitRotsQ, tCostG_append, tCostG_cons]
    have := tCostG_emitRotQ_le g
    have := tCostG_emitRotsQ_le gs
    omega

/-- **The stage input behind the fold has at most the T-cost of the circuit.** -/
theorem tCostG_emitRotsQ_foldPhasesX (gs : List (Gate n)) :
    tCostG (emitRotsQ (foldPhasesX gs).1) ≤ tCostG gs :=
  (tCostG_emitRotsQ_le _).trans (tCostG_foldPhasesX gs)

end CatCrypt.Quantum.QrunchPhaseFoldX
