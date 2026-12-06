/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLWP
public import CatCrypt.Quantum.HQPL
public import CatCrypt.Quantum.QRegisterMeas

/-!
# Probability rules for QPL weakest preconditions

Rules of the syntax-directed weakest precondition `wpQPL` for the derived constructs of QPL
and HQPL: a gate list in front of a program is the unitary rule at the matrix of the list; a
register operation of HQPL is the unitary rule at the matrix of its lowering; `k` repetitions
of a gate list follow an invariant family; sequential composition is composition of weakest
preconditions; and the measurement of a typed register in the computational basis has the
weakest precondition `∑ᵥ Πᵥ (Q v) Πᵥ`, with `Πᵥ` the projector onto the basis states on which
the register holds `v`.

## Main definitions

* `regProj r v` — the diagonal projector onto the basis states `x` with `r.val x = v`.

## Main results

* `wpQPL_applyGates_val` — `wp(l; k, Q) = Lᴴ wp(k, Q) L` with `L = listMatrix l`.
* `wpQPL_lowerHQPL_custom_val` — the unitary rule for a register operation of HQPL.
* `conj_listMatrix_powGates_of_inv` — the invariant rule for `powGates l k`.
* `wpQPL_bind` — `wp(p >>= f, Q) = wp(p, a ↦ wp(f a, Q))`.
* `lowerXQPL_measReg` — the register measurement lowers to itself.
* `wpQPL_measReg_apply` — the entries of the weakest precondition of a register measurement.
* `wpQPL_measReg_val` — `wp(measReg r, Q) = ∑ᵥ Πᵥ (Q v) Πᵥ`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QPLWP
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.HQPL CatCrypt.Quantum.QRegister
open CatCrypt.Quantum.Optimization.DisjointCommute (gbit)
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons listMatrix_append)
open CatCrypt.Quantum.QHL (Effect)

noncomputable section

namespace CatCrypt.Quantum.QPLWPRules

variable {n : ℕ} {α β : Type}

/-! ## Gate lists and register operations -/

/-- **Gate lists.** The weakest precondition of a gate list followed by `k` is the conjugate
    of the weakest precondition of `k` by the matrix of the list. -/
theorem wpQPL_applyGates_val (l : List (Gate n)) (k : QPL n α) (Q : α → Effect (2 ^ n)) :
    (wpQPL (XQPL.applyGates l k) Q).val
      = (listMatrix l)ᴴ * (wpQPL k Q).val * listMatrix l := by
  induction l with
  | nil => simp [XQPL.applyGates, listMatrix_nil]
  | cons g l ih =>
    have hc : XQPL.applyGates (g :: l) k = .gate g (XQPL.applyGates l k) := rfl
    rw [hc, wpQPL_gate_val, ih, listMatrix_cons, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The lowering of a register operation is its gate list in front of the lowered rest. -/
theorem lowerHQPL_custom (op : RegisterOps n) (k : HQPLProg n α) :
    lowerHQPL (.custom op k : HQPLProg n α)
      = XQPL.applyGates (lowerRegisterOp op) (lowerHQPL k) := rfl

/-- The lowering of a gate. -/
theorem lowerHQPL_gate (g : Gate n) (k : HQPLProg n α) :
    lowerHQPL (.gate g k : HQPLProg n α) = .gate g (lowerHQPL k) := rfl

/-- The lowering of a measurement. -/
theorem lowerHQPL_meas (i : Fin n) (kt kf : HQPLProg n α) :
    lowerHQPL (.meas i kt kf : HQPLProg n α) = .meas i (lowerHQPL kt) (lowerHQPL kf) := rfl

/-- The lowering of a gate list in front of a program. -/
theorem lowerHQPL_applyGates (l : List (Gate n)) (k : HQPLProg n α) :
    lowerHQPL (XQPL.applyGates l k : HQPLProg n α) = XQPL.applyGates l (lowerHQPL k) := by
  induction l with
  | nil => rfl
  | cons g l ih => exact congrArg (XQPL.gate g) ih

/-- **Register operations.** The weakest precondition of a register operation of HQPL is
    the conjugate by the matrix of its lowering. -/
theorem wpQPL_lowerHQPL_custom_val (op : RegisterOps n) (k : HQPLProg n α)
    (Q : α → Effect (2 ^ n)) :
    (wpQPL (lowerHQPL (.custom op k : HQPLProg n α)) Q).val
      = (listMatrix (lowerRegisterOp op))ᴴ * (wpQPL (lowerHQPL k) Q).val
          * listMatrix (lowerRegisterOp op) := by
  rw [lowerHQPL_custom, wpQPL_applyGates_val]

/-- **Invariant rule for repeated gate lists.** If conjugating `I j` by the matrix of `l`
    gives `I (j + 1)`, then conjugating `I 0` by the matrix of `k` repetitions of `l`
    gives `I k`. -/
theorem conj_listMatrix_powGates_of_inv (l : List (Gate n))
    (I : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hI : ∀ j, (listMatrix l)ᴴ * I j * listMatrix l = I (j + 1)) (k : ℕ) :
    (listMatrix (powGates l k))ᴴ * I 0 * listMatrix (powGates l k) = I k := by
  induction k with
  | zero => simp [listMatrix_powGates]
  | succ k ih =>
    rw [listMatrix_powGates, pow_succ, conjTranspose_mul, ← listMatrix_powGates, ← hI k, ← ih]
    simp only [Matrix.mul_assoc]

/-! ## Sequential composition -/

/-- **Sequential composition.** -/
theorem wpQPL_bind (p : QPL n α) (f : α → QPL n β) (Q : β → Effect (2 ^ n)) :
    wpQPL (p.bind f) Q = wpQPL p fun a => wpQPL (f a) Q := by
  induction p with
  | custom e => exact e.elim
  | ret a => rfl
  | gate g k ih =>
    show wpQPL (.gate g (k.bind f)) Q = _
    simp only [wpQPL, ih]
  | meas i kt kf iht ihf =>
    show wpQPL (.meas i (kt.bind f) (kf.bind f)) Q = _
    simp only [wpQPL, iht, ihf]
  | fail => rfl

/-! ## Register measurement -/

/-- The diagonal projector onto the basis states on which the register `r` holds `v`. -/
def regProj {w : ℕ} (r : Reg n w) (v : Fin (2 ^ w)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun x => if r.val x = v then 1 else 0

/-- The register measurement lowers to itself. -/
theorem lowerXQPL_measAux {w : ℕ} (r : Reg n w) :
    ∀ (m : ℕ) (acc : Fin w → Fin 2),
      lowerHQPL (r.measAux (Ops := RegisterOps n) m acc) = r.measAux (Ops := Empty) m acc
  | 0, acc => rfl
  | m + 1, acc => by
    by_cases hm : m < w
    · simp only [Reg.measAux, hm, dite_true]
      exact congrArg₂ (XQPL.meas (r.q ⟨m, hm⟩)) (lowerXQPL_measAux r m _)
        (lowerXQPL_measAux r m _)
    · simp only [Reg.measAux, hm, dite_false, lowerXQPL_measAux r m]

/-- The register measurement lowers to itself. -/
theorem lowerXQPL_measReg {w : ℕ} (r : Reg n w) :
    lowerHQPL (r.measReg (Ops := RegisterOps n)) = r.measReg (Ops := Empty) :=
  lowerXQPL_measAux r w _

/-- The bit string read by the partial register measurement `measAux m acc` on the basis
    state `x`: the bits of `x` below position `m` and those of `acc` from `m` on. -/
def readBits {w : ℕ} (r : Reg n w) (m : ℕ) (acc : Fin w → Fin 2) (x : Fin (2 ^ n)) :
    Fin w → Fin 2 :=
  fun i => if i.val < m then gbit n (r.q i) x.val else acc i

/-- The entries of the weakest precondition of a partial register measurement. -/
theorem wpQPL_measAux_apply {w : ℕ} (r : Reg n w) (Q : Fin (2 ^ w) → Effect (2 ^ n)) :
    ∀ (m : ℕ) (acc : Fin w → Fin 2) (x y : Fin (2 ^ n)),
      (wpQPL (r.measAux (Ops := Empty) m acc) Q).val x y
        = if ∀ i : Fin w, i.val < m → gbit n (r.q i) x.val = gbit n (r.q i) y.val
          then (Q ((bitEquiv w).symm (readBits r m acc x))).val x y else 0
  | 0, acc, x, y => by
    have hb : readBits r 0 acc x = acc := funext fun i => by simp [readBits]
    simp [Reg.measAux, hb]
  | m + 1, acc, x, y => by
    by_cases hm : m < w
    · have hmeas : r.measAux (Ops := Empty) (m + 1) acc
          = .meas (r.q ⟨m, hm⟩) (r.measAux m (Function.update acc ⟨m, hm⟩ 1))
              (r.measAux m (Function.update acc ⟨m, hm⟩ 0)) := by
        simp [Reg.measAux, hm]
      rw [hmeas, wpQPL_meas_val, ControlledGates.embedGate1_eq_diagonal _ (isDiagonal_qubitProj false),
        ControlledGates.embedGate1_eq_diagonal _ (isDiagonal_qubitProj true)]
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        wpQPL_measAux_apply r Q m]
      have hread : ∀ c, gbit n (r.q ⟨m, hm⟩) x.val = c →
          readBits r m (Function.update acc ⟨m, hm⟩ c) x = readBits r (m + 1) acc x := by
        intro c hc
        funext i
        by_cases hi : i.val < m
        · simp [readBits, hi, Nat.lt_succ_of_lt hi]
        · by_cases him : i = ⟨m, hm⟩
          · subst him
            simp [readBits, hc]
          · have hne : ¬ i.val < m + 1 := fun h => him (Fin.ext (by show i.val = m; omega))
            simp [readBits, hi, hne, Function.update_of_ne him]
      have hcond : (∀ i : Fin w, i.val ≤ m →
            gbit n (r.q i) x.val = gbit n (r.q i) y.val) ↔
          (∀ i : Fin w, i.val < m → gbit n (r.q i) x.val = gbit n (r.q i) y.val) ∧
            gbit n (r.q ⟨m, hm⟩) x.val = gbit n (r.q ⟨m, hm⟩) y.val := by
        constructor
        · intro h
          exact ⟨fun i hi => h i (by omega), h _ (by simp)⟩
        · rintro ⟨h, hm'⟩ i hi
          by_cases him : i.val < m
          · exact h i him
          · have : i = ⟨m, hm⟩ := Fin.ext (by show i.val = m; omega)
            subst this
            exact hm'
      rcases Fin.exists_fin_two.mp ⟨gbit n (r.q ⟨m, hm⟩) x.val, rfl⟩ with hx | hx <;>
      rcases Fin.exists_fin_two.mp ⟨gbit n (r.q ⟨m, hm⟩) y.val, rfl⟩ with hy | hy <;>
        simp [QPL.qubitProj, hx, hy, hcond, hread _ hx]
    · have hmeas : r.measAux (Ops := Empty) (m + 1) acc = r.measAux m acc := by
        simp [Reg.measAux, hm]
      have hread : readBits r m acc x = readBits r (m + 1) acc x := by
        funext i
        have h1 : i.val < m := by omega
        simp [readBits, h1, Nat.lt_succ_of_lt h1]
      have hcond : (∀ i : Fin w, i.val < m + 1 →
            gbit n (r.q i) x.val = gbit n (r.q i) y.val) ↔
          (∀ i : Fin w, i.val < m → gbit n (r.q i) x.val = gbit n (r.q i) y.val) :=
        ⟨fun h i _ => h i (by omega), fun h i _ => h i (by omega)⟩
      rw [hmeas, wpQPL_measAux_apply r Q m, hread]
      simp only [hcond]

/-- **Register measurement, entrywise.** The weakest precondition of the measurement of `r`
    at `Q` has the entry `(Q v) x y` where `x` and `y` both carry the value `v` of `r`, and
    `0` where the values differ. -/
theorem wpQPL_measReg_apply {w : ℕ} (r : Reg n w) (Q : Fin (2 ^ w) → Effect (2 ^ n))
    (x y : Fin (2 ^ n)) :
    (wpQPL (r.measReg (Ops := Empty)) Q).val x y
      = if r.val x = r.val y then (Q (r.val x)).val x y else 0 := by
  have hv : ∀ z : Fin (2 ^ n), r.val z = (bitEquiv w).symm fun i => gbit n (r.q i) z.val :=
    fun _ => rfl
  have hb : readBits r w (fun _ => 0) x = fun i => gbit n (r.q i) x.val :=
    funext fun i => by simp [readBits, i.isLt]
  have hc : (∀ i : Fin w, i.val < w → gbit n (r.q i) x.val = gbit n (r.q i) y.val)
      ↔ r.val x = r.val y := by
    rw [hv, hv, (bitEquiv w).symm.injective.eq_iff, funext_iff]
    exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
  rw [Reg.measReg, wpQPL_measAux_apply, hb, ← hv]
  simp only [hc]

/-- **Register measurement.** `wp(measReg r, Q) = ∑ᵥ Πᵥ (Q v) Πᵥ`. -/
theorem wpQPL_measReg_val {w : ℕ} (r : Reg n w) (Q : Fin (2 ^ w) → Effect (2 ^ n)) :
    (wpQPL (r.measReg (Ops := Empty)) Q).val
      = ∑ v, regProj r v * (Q v).val * regProj r v := by
  ext x y
  rw [wpQPL_measReg_apply, Matrix.sum_apply]
  simp only [regProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [Finset.sum_eq_single (r.val x)]
  · by_cases h : r.val x = r.val y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

end CatCrypt.Quantum.QPLWPRules
