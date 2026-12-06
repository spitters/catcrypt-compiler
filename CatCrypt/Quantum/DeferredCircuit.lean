/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DeferredMeasurement
public import CatCrypt.Quantum.ControlledGates
public import CatCrypt.Quantum.QFT.Offset

@[expose] public section

set_option autoImplicit false

/-!
# The deferred-measurement circuit of a QPL program

`deferCirc p` is a gate circuit on `n + p.measCount` qubits: the register of `p`
followed by one ancilla qubit for each measurement node of `p`. A gate of `p` acts on
the register; a measurement node `meas i t f` becomes the CNOT from qubit `i` to the
node's ancilla, followed by the circuits of `t` and `f` controlled on that ancilla
(`ControlledGates.branchGates`), `t` on `|1⟩` and `f` on `|0⟩`. The ancilla qubit of a
node is placed directly after the qubits of the enclosing nodes, the ancillas of `t`
after it and those of `f` after those of `t`; the circuits of the branches are built
with the qubits of the enclosing nodes as idle qubits (`deferGates p pad`, with `pad`
idle qubits between the register and the ancillas of `p`), so that every branch circuit
is placed on a prefix of the register (`QFT.shiftReg` with start `0`) and a nested node
is controlled by one ancilla qubit at a time.

The basis index of `n + p.measCount` qubits is read as a register index and an ancilla
configuration through `regEquiv p`, the most significant qubits first. Along it the
matrix of `deferCirc p` is the deferred unitary `Deferral.deferU p`.

## Main definitions

* `Deferral.deferGates p pad` — the gate list of the deferred circuit with `pad` idle
  qubits between the register and the ancillas.
* `Deferral.deferCirc p` — the deferred-measurement circuit of `p`.
* `Deferral.regEquiv p` — the basis index of `n + p.measCount` qubits as a register
  index and an ancilla configuration of `p`.
* `Deferral.ancInit p ρ` — the state `ρ ⊗ |0…0⟩⟨0…0|` on the register and the ancillas.
* `DeferredMeasurement p` — a circuit on the register and ancillas whose ancilla blocks
  give the outcomes of `p.denote`; `mkDeferredMeasurement p` builds it from `deferCirc`,
  and `DeferredMeasurement.withCircuit` replaces the circuit by one with the same channel.

## Main results

* `Deferral.listMatrix_deferGates` — the matrix of `deferGates p pad` is
  `deferU p ⊗ I` on the idle qubits, reindexed.
* `Deferral.unitaryDenote_deferCirc` — the circuit `deferCirc p` denotes the channel of
  `deferU p` reindexed along `regEquiv p`.
* `Deferral.denote_branch_eq_deferCirc` — outcome `x` of `p.denote` on `ρ` is the sum of
  the ancilla blocks, at the ancilla configurations with outcome `x`, of the circuit
  `deferCirc p` applied to `ρ ⊗ |0…0⟩⟨0…0|`.
* `Deferral.sum_denote_branch_eq_deferCirc` — for a program without `fail`, the sum over
  outcomes of `p.denote` is the partial trace over the ancillas of the circuit output.
-/

open scoped Matrix Kronecker
open CatCrypt.Quantum CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.UnitaryChannel CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons mapGate shiftReg splitReg
  splitReg_val padMatrix padMatrix_apply embedGate1_shiftReg gateEmbedding_mapGate_shiftReg
  listMatrix_map_shiftReg unitaryDenote_ofList)
open CatCrypt.Quantum.ControlledGates

noncomputable section

namespace CatCrypt.Quantum.QPL

namespace Deferral

variable {n : ℕ} {α : Type}

/-! ## Basis indices -/

/-- The basis index of `a + b` qubits as the indices of the first `a` qubits and the
    last `b` qubits; the first component is the most significant. -/
def catEquiv (a b : ℕ) : Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 a b).symm)

theorem catEquiv_val (a b : ℕ) (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    (catEquiv a b (x, y)).val = y.val + 2 ^ b * x.val := rfl

/-- The basis index of one qubit as a `Bool`. -/
def bitEquiv : Fin (2 ^ 1) ≃ Bool := (finCongr (pow_one 2)).trans finTwoEquiv

theorem bitEquiv_symm_val (b : Bool) : (bitEquiv.symm b).val = if b then 1 else 0 := by
  cases b <;> rfl

/-- The basis index of the ancilla qubits of `p` as an ancilla configuration: the
    ancilla of a measurement node, then those of its `t` branch, then those of its `f`
    branch. -/
def ancEquiv : (p : QPL n α) → Fin (2 ^ p.measCount) ≃ Anc p
  | .ret _ => (finCongr (pow_zero 2)).trans finOneEquiv
  | .gate _ k => ancEquiv k
  | .meas _ t f =>
    (catEquiv (1 + t.measCount) f.measCount).symm.trans
      ((Equiv.prodCongr ((catEquiv 1 t.measCount).symm.trans
        (Equiv.prodCongr bitEquiv (ancEquiv t))) (ancEquiv f)).trans
        (Equiv.prodAssoc _ _ _))
  | .fail => (finCongr (pow_zero 2)).trans finOneEquiv

theorem ancEquiv_meas_symm_val (i : Fin n) (t f : QPL n α) (b : Bool) (xt : Anc t)
    (xf : Anc f) :
    ((ancEquiv (.meas i t f)).symm (b, xt, xf) : Fin (2 ^ (XQPL.meas i t f).measCount)).val =
      ((ancEquiv f).symm xf).val + 2 ^ f.measCount *
        (((ancEquiv t).symm xt).val + 2 ^ t.measCount * (if b then 1 else 0)) := by
  rw [← bitEquiv_symm_val]
  rfl

/-- The all-`|0⟩` ancilla configuration is the basis index `0`. -/
theorem ancEquiv_symm_ancZero_val : (p : QPL n α) → ((ancEquiv p).symm (ancZero p)).val = 0
  | .ret _ => rfl
  | .gate _ k => ancEquiv_symm_ancZero_val k
  | .meas i t f => by
    have ht := ancEquiv_symm_ancZero_val t
    have hf := ancEquiv_symm_ancZero_val f
    show ((ancEquiv (.meas i t f)).symm (false, ancZero t, ancZero f)).val = 0
    rw [ancEquiv_meas_symm_val, ht, hf]
    simp
  | .fail => rfl

/-- The basis index of the register, `pad` idle qubits and the ancilla qubits of `p`. -/
def regPadEquiv (p : QPL n α) (pad : ℕ) :
    Fin (2 ^ (n + pad + p.measCount)) ≃ (Fin (2 ^ n) × Fin (2 ^ pad)) × Anc p :=
  (catEquiv (n + pad) p.measCount).symm.trans
    (Equiv.prodCongr (catEquiv n pad).symm (ancEquiv p))

theorem regPadEquiv_symm_val (p : QPL n α) (pad : ℕ) (s : Fin (2 ^ n)) (h : Fin (2 ^ pad))
    (a : Anc p) :
    ((regPadEquiv p pad).symm ((s, h), a)).val =
      ((ancEquiv p).symm a).val + 2 ^ p.measCount * (h.val + 2 ^ pad * s.val) := rfl

/-- The basis index of the register and the ancilla qubits of `p`. -/
def regEquiv (p : QPL n α) : Fin (2 ^ (n + p.measCount)) ≃ Fin (2 ^ n) × Anc p :=
  (catEquiv n p.measCount).symm.trans (Equiv.prodCongr (Equiv.refl _) (ancEquiv p))

theorem regEquiv_symm_val (p : QPL n α) (s : Fin (2 ^ n)) (a : Anc p) :
    ((regEquiv p).symm (s, a)).val = ((ancEquiv p).symm a).val + 2 ^ p.measCount * s.val :=
  rfl

/-! ## Idle qubits beside the register -/

/-- The reordering `(S × H) × A ≃ (S × A) × H`. -/
def idleEquiv (S H A : Type) : (S × H) × A ≃ (S × A) × H where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section Idle

variable {S H A : Type} [Fintype S] [Fintype H] [Fintype A] [DecidableEq S] [DecidableEq H]
  [DecidableEq A]

/-- `M ⊗ I_H` on `(S × H) × A`: `M` acts on `S × A`, the identity on `H`. -/
def idleT (M : Matrix (S × A) (S × A) ℂ) : Matrix ((S × H) × A) ((S × H) × A) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (idleEquiv S H A).symm (M ⊗ₖ (1 : Matrix H H ℂ))

theorem idleT_apply (M : Matrix (S × A) (S × A) ℂ) (x y : (S × H) × A) :
    idleT M x y = M (x.1.1, x.2) (y.1.1, y.2) * (1 : Matrix H H ℂ) x.1.2 y.1.2 := rfl

theorem idleT_mul (M N : Matrix (S × A) (S × A) ℂ) :
    idleT (H := H) (M * N) = idleT M * idleT N := by
  rw [idleT, idleT, idleT, ← map_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem idleT_add (M N : Matrix (S × A) (S × A) ℂ) :
    idleT (H := H) (M + N) = idleT M + idleT N := by
  rw [idleT, idleT, idleT, ← map_add, Matrix.add_kronecker]

theorem idleT_one : idleT (H := H) (1 : Matrix (S × A) (S × A) ℂ) = 1 := by
  rw [idleT, Matrix.one_kronecker_one, map_one]

/-- The algebra of one measurement node, moved through `idleT` and a reindexing. -/
theorem reindex_idleT_node {X : Type} [Fintype X] [DecidableEq X] (e : (S × H) × A ≃ X)
    (P₀ L₀ P₁ L₁ E₀ E₁ Y : Matrix (S × A) (S × A) ℂ) :
    (Matrix.reindexAlgEquiv ℂ ℂ e (idleT P₀) * Matrix.reindexAlgEquiv ℂ ℂ e (idleT L₀) +
        Matrix.reindexAlgEquiv ℂ ℂ e (idleT P₁) * Matrix.reindexAlgEquiv ℂ ℂ e (idleT L₁)) *
      (Matrix.reindexAlgEquiv ℂ ℂ e (idleT E₀) +
        Matrix.reindexAlgEquiv ℂ ℂ e (idleT E₁) * Matrix.reindexAlgEquiv ℂ ℂ e (idleT Y)) =
      Matrix.reindexAlgEquiv ℂ ℂ e (idleT ((P₀ * L₀ + P₁ * L₁) * (E₀ + E₁ * Y))) := by
  simp only [idleT_mul, idleT_add, map_mul, map_add]

end Idle

/-! ## The circuit -/

theorem le_reg (p : QPL n α) (pad : ℕ) : 0 + n ≤ n + pad + p.measCount := by omega

theorem measCount_meas (i : Fin n) (t f : QPL n α) :
    (XQPL.meas i t f).measCount = 1 + t.measCount + f.measCount := rfl

/-- The ancilla qubit of the measurement node `meas i t f`, after the register and the
    `pad` idle qubits. -/
def nodeQubit (i : Fin n) (t f : QPL n α) (pad : ℕ) : Fin (n + pad + (XQPL.meas i t f).measCount) :=
  ⟨n + pad, by rw [measCount_meas]; omega⟩

theorem le_t (i : Fin n) (t f : QPL n α) (pad : ℕ) :
    0 + (n + (pad + 1) + t.measCount) ≤ n + pad + (XQPL.meas i t f).measCount := by
  rw [measCount_meas]; omega

theorem le_f (i : Fin n) (t f : QPL n α) (pad : ℕ) :
    0 + (n + (pad + 1 + t.measCount) + f.measCount) ≤ n + pad + (XQPL.meas i t f).measCount := by
  rw [measCount_meas]; omega

theorem le_node (i : Fin n) (t f : QPL n α) (pad : ℕ) :
    n + pad + 1 ≤ n + pad + (XQPL.meas i t f).measCount := by
  rw [measCount_meas]; omega

/-- The gate list of the deferred circuit of `p`, with `pad` idle qubits between the
    register and the ancilla qubits of `p`. -/
def deferGates : (p : QPL n α) → (pad : ℕ) → List (Gate (n + pad + p.measCount))
  | .ret _, _ => []
  | .gate g k, pad => mapGate (shiftReg (le_reg (.gate g k) pad)) g :: deferGates k pad
  | .meas i t f, pad =>
    Gate.CNOT (shiftReg (le_reg (.meas i t f) pad) i) (nodeQubit i t f pad) ::
      branchGates (nodeQubit i t f pad)
        ((deferGates f (pad + 1 + t.measCount)).map (mapGate (shiftReg (le_f i t f pad))))
        ((deferGates t (pad + 1)).map (mapGate (shiftReg (le_t i t f pad))))
  | .fail, _ => []

/-- The deferred-measurement circuit of `p` on the register and one ancilla qubit for
    each measurement node. -/
def deferCirc (p : QPL n α) : Circuit (n + p.measCount) :=
  Circuit.ofList (deferGates p 0)

/-! ## The gates avoid the idle qubits -/

theorem shiftReg_ne {m N : ℕ} (h : 0 + m ≤ N) (j : Fin m) (c : Fin N)
    (hc : ∀ hlt : c.val < m, j ≠ ⟨c.val, hlt⟩) : shiftReg h j ≠ c := by
  intro e
  have hv : 0 + j.val = c.val := congrArg Fin.val e
  exact hc (by omega) (Fin.ext (by simp only at hv ⊢; omega))

/-- A gate relabelled into a prefix of the register avoids every qubit its source
    avoids and every qubit after the prefix. -/
theorem avoids_mapGate_shiftReg {m N : ℕ} (h : 0 + m ≤ N) (g : Gate m) (c : Fin N)
    (hc : ∀ hlt : c.val < m, Avoids ⟨c.val, hlt⟩ g) : Avoids c (mapGate (shiftReg h) g) := by
  cases g <;> simp only [mapGate, Avoids] at hc ⊢ <;>
    first
    | exact shiftReg_ne h _ c hc
    | exact ⟨shiftReg_ne h _ c fun hlt => (hc hlt).1, shiftReg_ne h _ c fun hlt => (hc hlt).2⟩

theorem avoids_branchGates {N : ℕ} {c d : Fin N} (hcd : c ≠ d) {L₀ L₁ : List (Gate N)}
    (h₀ : ∀ g ∈ L₀, Avoids d g) (h₁ : ∀ g ∈ L₁, Avoids d g) :
    ∀ g ∈ branchGates c L₀ L₁, Avoids d g := by
  intro g hg
  simp only [branchGates, List.mem_cons, List.mem_append] at hg
  rcases hg with rfl | hg | rfl | hg
  · exact hcd
  · exact avoids_ctrlList hcd h₀ g hg
  · exact hcd
  · exact avoids_ctrlList hcd h₁ g hg

/-- The gates of `deferGates p pad` avoid the idle qubits `[n, n + pad)`. -/
theorem deferGates_avoids : (p : QPL n α) → (pad : ℕ) →
    ∀ g ∈ deferGates p pad, ∀ c : Fin (n + pad + p.measCount), n ≤ c.val → c.val < n + pad →
      Avoids c g
  | .ret _, _, g, hg, _, _, _ => by simp [deferGates] at hg
  | .fail, _, g, hg, _, _, _ => by simp [deferGates] at hg
  | .gate g₀ k, pad, g, hg, c, hc₁, hc₂ => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact avoids_mapGate_shiftReg _ _ c fun hlt => absurd hlt (by omega)
    · exact deferGates_avoids k pad g hg c hc₁ hc₂
  | .meas i t f, pad, g, hg, c, hc₁, hc₂ => by
    simp only [deferGates, List.mem_cons] at hg
    have hne : nodeQubit i t f pad ≠ c := by
      intro e; have := congrArg Fin.val e; simp only [nodeQubit] at this; omega
    rcases hg with rfl | hg
    · refine ⟨shiftReg_ne _ i c fun hlt => ?_, hne⟩
      intro e; have := congrArg Fin.val e; simp only at this; omega
    · refine avoids_branchGates hne ?_ ?_ g hg
      · intro g' hg'
        obtain ⟨g'', hg'', rfl⟩ := List.mem_map.mp hg'
        exact avoids_mapGate_shiftReg _ _ c fun hlt =>
          deferGates_avoids f _ g'' hg'' _ (by simp only; omega) (by simp only; omega)
      · intro g' hg'
        obtain ⟨g'', hg'', rfl⟩ := List.mem_map.mp hg'
        exact avoids_mapGate_shiftReg _ _ c fun hlt =>
          deferGates_avoids t _ g'' hg'' _ (by simp only; omega) (by simp only; omega)

/-! ## The factors of the circuit along `regPadEquiv` -/

theorem reindexAlgEquiv_apply_apply {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (e : X ≃ Y) (M : Matrix X X ℂ) (x y : X) :
    Matrix.reindexAlgEquiv ℂ ℂ e M (e x) (e y) = M x y := by
  simp [Matrix.coe_reindexAlgEquiv]

/-- On one qubit, `embedGate1` is the gate itself. -/
theorem embedGate1_one_qubit (G : Matrix (Fin 2) (Fin 2) ℂ) : embedGate1 1 0 G = G := by
  ext r c
  simp [embedGate1]
  fin_cases r <;> fin_cases c <;> simp

/-- The register index is the leading block of `regPadEquiv`. -/
theorem regPadEquiv_symm_eq_splitReg (p : QPL n α) (pad : ℕ) (s : Fin (2 ^ n))
    (h : Fin (2 ^ pad)) (a : Anc p) :
    (regPadEquiv p pad).symm ((s, h), a) =
      splitReg (le_reg p pad) ((⟨0, by simp⟩, s), Fin.cast (congrArg (2 ^ ·) (by omega))
        (catEquiv pad p.measCount (h, (ancEquiv p).symm a))) := by
  apply Fin.ext
  rw [splitReg_val, regPadEquiv_symm_val]
  simp only [Fin.val_cast, catEquiv_val]
  rw [show n + pad + p.measCount - 0 - n = pad + p.measCount by omega, pow_add]
  ring

/-- A matrix on the register, padded on a prefix, is `M ⊗ I` along `regPadEquiv`. -/
theorem padMatrix_le_reg (p : QPL n α) (pad : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    padMatrix (le_reg p pad) M = Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv p pad).symm
      (idleT (M ⊗ₖ (1 : Matrix (Anc p) (Anc p) ℂ))) := by
  ext x y
  obtain ⟨⟨⟨s, h⟩, a⟩, rfl⟩ := (regPadEquiv p pad).symm.surjective x
  obtain ⟨⟨⟨s', h'⟩, a'⟩, rfl⟩ := (regPadEquiv p pad).symm.surjective y
  rw [reindexAlgEquiv_apply_apply, idleT_apply,
    regPadEquiv_symm_eq_splitReg, regPadEquiv_symm_eq_splitReg, padMatrix_apply]
  simp only [Matrix.one_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
    Matrix.kronecker_apply]
  by_cases hh : h = h' <;> by_cases ha : a = a' <;> simp [hh, ha]

section Lift

variable {S At Af : Type} [DecidableEq At] [DecidableEq Af]

local notation:100 A " ⊗ᵖ " B => Matrix.kroneckerMap (· * ·) A B

/-- `M` on `S × At`, the identity on the node ancilla and on `Af`. -/
def tLift (M : Matrix (S × At) (S × At) ℂ) :
    Matrix (S × (Bool × At × Af)) (S × (Bool × At × Af)) ℂ :=
  Matrix.of fun x y => M (x.1, x.2.2.1) (y.1, y.2.2.1) * (1 : Matrix Bool Bool ℂ) x.2.1 y.2.1 *
    (1 : Matrix Af Af ℂ) x.2.2.2 y.2.2.2

/-- `M` on `S × Af`, the identity on the node ancilla and on `At`. -/
def fLift (M : Matrix (S × Af) (S × Af) ℂ) :
    Matrix (S × (Bool × At × Af)) (S × (Bool × At × Af)) ℂ :=
  Matrix.of fun x y => M (x.1, x.2.2.2) (y.1, y.2.2.2) * (1 : Matrix Bool Bool ℂ) x.2.1 y.2.1 *
    (1 : Matrix At At ℂ) x.2.2.1 y.2.2.1

theorem reindex_proj0 :
    Matrix.reindex finTwoEquiv finTwoEquiv proj0 = Matrix.diagonal fun b => if b then 0 else 1 := by
  ext b b'; cases b <;> cases b' <;> simp [proj0, finTwoEquiv]

theorem reindex_proj1 :
    Matrix.reindex finTwoEquiv finTwoEquiv proj1 = Matrix.diagonal fun b => if b then 1 else 0 := by
  ext b b'; cases b <;> cases b' <;> simp [proj1, finTwoEquiv]

theorem one_kronecker_diagonal_kronecker_one [Fintype S] [DecidableEq S] (d : Bool → ℂ) :
    ((1 : Matrix S S ℂ) ⊗ᵖ (Matrix.diagonal d ⊗ᵖ (1 : Matrix (At × Af) (At × Af) ℂ))) =
      Matrix.diagonal fun x : S × (Bool × At × Af) => d x.2.1 := by
  ext ⟨s, b, xt, xf⟩ ⟨s', b', xt', xf'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hs : s = s' <;> by_cases hb : b = b' <;> by_cases ht : xt = xt' <;>
    by_cases hf : xf = xf' <;> simp [hs, hb, ht, hf]

/-- The two branch circuits controlled on the node ancilla form `ctrlB`. -/
theorem branch_eq_ctrlB [Fintype S] [Fintype At] [Fintype Af] [DecidableEq S]
    (Mt : Matrix (S × At) (S × At) ℂ) (Mf : Matrix (S × Af) (S × Af) ℂ) :
    ((1 : Matrix S S ℂ) ⊗ᵖ (Matrix.reindex finTwoEquiv finTwoEquiv proj0 ⊗ᵖ
        (1 : Matrix (At × Af) (At × Af) ℂ))) * fLift Mf +
      ((1 : Matrix S S ℂ) ⊗ᵖ (Matrix.reindex finTwoEquiv finTwoEquiv proj1 ⊗ᵖ
        (1 : Matrix (At × Af) (At × Af) ℂ))) * tLift Mt = ctrlB Mt Mf := by
  rw [reindex_proj0, reindex_proj1, one_kronecker_diagonal_kronecker_one,
    one_kronecker_diagonal_kronecker_one]
  ext ⟨s, b, xt, xf⟩ ⟨s', b', xt', xf'⟩
  simp only [Matrix.add_apply, Matrix.diagonal_mul, tLift, fLift, ctrlB, Matrix.of_apply,
    Matrix.one_apply]
  cases b <;> cases b' <;> simp [mul_comm]

/-- The CNOT from register qubit `i` to the node ancilla is `measRec`. -/
theorem cnot_eq_measRec [Fintype At] [Fintype Af] (i : Fin n) :
    (embedGate1 n i proj0 ⊗ᵖ (1 : Matrix (Bool × At × Af) (Bool × At × Af) ℂ)) +
      (embedGate1 n i proj1 ⊗ᵖ (1 : Matrix (Bool × At × Af) (Bool × At × Af) ℂ)) *
        ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ᵖ
          (Matrix.reindex finTwoEquiv finTwoEquiv pauliX ⊗ᵖ
            (1 : Matrix (At × Af) (At × Af) ℂ))) = measRec i (At × Af) := by
  have h0 : boolFlip false = 1 := by
    ext b b'; cases b <;> cases b' <;> simp [boolFlip]
  have h1 : boolFlip true = Matrix.reindex finTwoEquiv finTwoEquiv pauliX := by
    ext b b'; cases b <;> cases b' <;> simp [boolFlip, pauliX, finTwoEquiv]
  have hq0 : QPL.qubitProj false = proj0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [QPL.qubitProj, proj0]
  have hq1 : QPL.qubitProj true = proj1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [QPL.qubitProj, proj1]
  rw [measRec, Fintype.sum_bool, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    h0, h1, hq0, hq1, Matrix.one_kronecker_one, add_comm]

end Lift

section Node

variable (i : Fin n) (t f : QPL n α) (pad : ℕ)

/-- The ancilla qubit of the node, the leading block before the ancillas of the
    branches. -/
theorem regPadEquiv_symm_eq_splitReg_node (s : Fin (2 ^ n)) (h : Fin (2 ^ pad)) (b : Bool)
    (xt : Anc t) (xf : Anc f) :
    (regPadEquiv (.meas i t f) pad).symm ((s, h), (b, xt, xf)) =
      splitReg (le_node i t f pad) ((catEquiv n pad (s, h), bitEquiv.symm b),
        Fin.cast (congrArg (2 ^ ·) (by rw [measCount_meas]; omega))
          (catEquiv t.measCount f.measCount ((ancEquiv t).symm xt, (ancEquiv f).symm xf))) := by
  apply Fin.ext
  refine (regPadEquiv_symm_val (.meas i t f) pad s h (b, xt, xf)).trans ?_
  rw [splitReg_val, ancEquiv_meas_symm_val]
  simp only [Fin.val_cast, catEquiv_val, bitEquiv_symm_val]
  rw [show n + pad + (XQPL.meas i t f).measCount - (n + pad) - 1 =
      t.measCount + f.measCount by rw [measCount_meas]; omega, measCount_meas, pow_add,
    pow_add, pow_add]
  ring

/-- The `t` branch is a prefix of the register with the node qubit idle. -/
theorem regPadEquiv_symm_eq_splitReg_t (s : Fin (2 ^ n)) (h : Fin (2 ^ pad)) (b : Bool)
    (xt : Anc t) (xf : Anc f) :
    (regPadEquiv (.meas i t f) pad).symm ((s, h), (b, xt, xf)) =
      splitReg (le_t i t f pad) ((⟨0, by simp⟩,
          (regPadEquiv t (pad + 1)).symm ((s, catEquiv pad 1 (h, bitEquiv.symm b)), xt)),
        Fin.cast (congrArg (2 ^ ·) (by rw [measCount_meas]; omega)) ((ancEquiv f).symm xf)) := by
  apply Fin.ext
  refine (regPadEquiv_symm_val (.meas i t f) pad s h (b, xt, xf)).trans ?_
  rw [splitReg_val, regPadEquiv_symm_val, ancEquiv_meas_symm_val]
  simp only [Fin.val_cast, catEquiv_val, bitEquiv_symm_val]
  rw [show n + pad + (XQPL.meas i t f).measCount - 0 - (n + (pad + 1) + t.measCount) =
      f.measCount by rw [measCount_meas]; omega, measCount_meas, pow_add, pow_add, pow_add,
    pow_succ]
  ring

/-- The `f` branch is a prefix of the register with the node qubit and the ancillas of
    `t` idle. -/
theorem regPadEquiv_symm_eq_splitReg_f (s : Fin (2 ^ n)) (h : Fin (2 ^ pad)) (b : Bool)
    (xt : Anc t) (xf : Anc f) :
    (regPadEquiv (.meas i t f) pad).symm ((s, h), (b, xt, xf)) =
      splitReg (le_f i t f pad) ((⟨0, by simp⟩,
          (regPadEquiv f (pad + 1 + t.measCount)).symm
            ((s, catEquiv (pad + 1) t.measCount (catEquiv pad 1 (h, bitEquiv.symm b),
              (ancEquiv t).symm xt)), xf)),
        ⟨0, by positivity⟩) := by
  apply Fin.ext
  refine (regPadEquiv_symm_val (.meas i t f) pad s h (b, xt, xf)).trans ?_
  rw [splitReg_val, regPadEquiv_symm_val, ancEquiv_meas_symm_val]
  simp only [catEquiv_val, bitEquiv_symm_val]
  rw [show n + pad + (XQPL.meas i t f).measCount - 0 -
      (n + (pad + 1 + t.measCount) + f.measCount) = 0 by rw [measCount_meas]; omega,
    measCount_meas, pow_add, pow_add, pow_add, pow_add, pow_succ]
  ring

/-- A one-qubit gate on the node qubit is `I ⊗ G ⊗ I` along `regPadEquiv`. -/
theorem embedGate1_nodeQubit (G : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 _ (nodeQubit i t f pad) G =
      Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv (.meas i t f) pad).symm
        (idleT (A := Anc (XQPL.meas i t f)) (H := Fin (2 ^ pad))
          ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ
            (Matrix.reindex finTwoEquiv finTwoEquiv G ⊗ₖ
              (1 : Matrix (Anc t × Anc f) (Anc t × Anc f) ℂ)))) := by
  have hq : nodeQubit i t f pad = shiftReg (le_node i t f pad) 0 := Fin.ext rfl
  rw [hq, embedGate1_shiftReg, embedGate1_one_qubit]
  ext x y
  obtain ⟨⟨⟨s, h⟩, ⟨b, xt, xf⟩⟩, rfl⟩ := (regPadEquiv (.meas i t f) pad).symm.surjective x
  obtain ⟨⟨⟨s', h'⟩, ⟨b', xt', xf'⟩⟩, rfl⟩ := (regPadEquiv (.meas i t f) pad).symm.surjective y
  rw [reindexAlgEquiv_apply_apply, idleT_apply, regPadEquiv_symm_eq_splitReg_node,
    regPadEquiv_symm_eq_splitReg_node, padMatrix_apply]
  simp only [Matrix.one_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  change ((if s = s' ∧ h = h' then 1 else 0) * G (finTwoEquiv.symm b) (finTwoEquiv.symm b') *
      if xt = xt' ∧ xf = xf' then 1 else 0) =
    (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) s s' * (G (finTwoEquiv.symm b) (finTwoEquiv.symm b') *
      (1 : Matrix (Anc t × Anc f) (Anc t × Anc f) ℂ) (xt, xf) (xt', xf')) *
      (if h = h' then 1 else 0)
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hs : s = s' <;> by_cases hh : h = h' <;> by_cases ht : xt = xt' <;>
    by_cases hf : xf = xf' <;> simp [hs, hh, ht, hf]

/-- The circuit of the `t` branch, placed on a prefix of the register, is `tLift` of its
    matrix along `regPadEquiv`. -/
theorem padMatrix_le_t (M : Matrix (Fin (2 ^ n) × Anc t) (Fin (2 ^ n) × Anc t) ℂ) :
    padMatrix (le_t i t f pad)
        (Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv t (pad + 1)).symm (idleT M)) =
      Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv (.meas i t f) pad).symm
        (idleT (A := Anc (XQPL.meas i t f)) (H := Fin (2 ^ pad)) (tLift (Af := Anc f) M)) := by
  ext x y
  obtain ⟨⟨⟨s, h⟩, ⟨b, xt, xf⟩⟩, rfl⟩ := (regPadEquiv (.meas i t f) pad).symm.surjective x
  obtain ⟨⟨⟨s', h'⟩, ⟨b', xt', xf'⟩⟩, rfl⟩ := (regPadEquiv (.meas i t f) pad).symm.surjective y
  rw [reindexAlgEquiv_apply_apply, regPadEquiv_symm_eq_splitReg_t,
    regPadEquiv_symm_eq_splitReg_t, padMatrix_apply, reindexAlgEquiv_apply_apply, idleT_apply]
  simp only [Matrix.one_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  change _ = M (s, xt) (s', xt') * (1 : Matrix Bool Bool ℂ) b b' *
      (1 : Matrix (Anc f) (Anc f) ℂ) xf xf' * (if h = h' then 1 else 0)
  simp only [Matrix.one_apply]
  by_cases hb : b = b' <;> by_cases hh : h = h' <;> by_cases hf : xf = xf' <;> simp [hb, hh, hf]

/-- The circuit of the `f` branch, placed on a prefix of the register, is `fLift` of its
    matrix along `regPadEquiv`. -/
theorem padMatrix_le_f (M : Matrix (Fin (2 ^ n) × Anc f) (Fin (2 ^ n) × Anc f) ℂ) :
    padMatrix (le_f i t f pad)
        (Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv f (pad + 1 + t.measCount)).symm (idleT M)) =
      Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv (.meas i t f) pad).symm
        (idleT (A := Anc (XQPL.meas i t f)) (H := Fin (2 ^ pad)) (fLift (At := Anc t) M)) := by
  ext x y
  obtain ⟨⟨⟨s, h⟩, ⟨b, xt, xf⟩⟩, rfl⟩ := (regPadEquiv (.meas i t f) pad).symm.surjective x
  obtain ⟨⟨⟨s', h'⟩, ⟨b', xt', xf'⟩⟩, rfl⟩ := (regPadEquiv (.meas i t f) pad).symm.surjective y
  rw [reindexAlgEquiv_apply_apply, regPadEquiv_symm_eq_splitReg_f,
    regPadEquiv_symm_eq_splitReg_f, padMatrix_apply, reindexAlgEquiv_apply_apply, idleT_apply]
  simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  change _ = M (s, xf) (s', xf') * (1 : Matrix Bool Bool ℂ) b b' *
      (1 : Matrix (Anc t) (Anc t) ℂ) xt xt' * (if h = h' then 1 else 0)
  simp only [Matrix.one_apply]
  by_cases hb : b = b' <;> by_cases hh : h = h' <;> by_cases ht : xt = xt' <;> simp [hb, hh, ht]

end Node

/-! ## The matrix of the circuit -/

/-- **The matrix of the deferred circuit.** Along `regPadEquiv p pad`, the matrix of
    `deferGates p pad` is the deferred unitary `deferU p` with the identity on the idle
    qubits. -/
theorem listMatrix_deferGates : (p : QPL n α) → (pad : ℕ) →
    listMatrix (deferGates p pad) = Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv p pad).symm
      (idleT (H := Fin (2 ^ pad)) (deferU p))
  | .ret a, pad => by
    show (1 : Matrix _ _ ℂ) = _
    rw [show deferU (XQPL.ret a : QPL n α) = 1 from rfl, idleT_one, map_one]
  | .fail, pad => by
    show (1 : Matrix _ _ ℂ) = _
    rw [show deferU (XQPL.fail : QPL n α) = 1 from rfl, idleT_one, map_one]
  | .gate g k, pad => by
    show listMatrix (mapGate (shiftReg (le_reg k pad)) g :: deferGates k pad) =
      Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv k pad).symm (idleT (H := Fin (2 ^ pad))
        (deferU k * Matrix.kroneckerMap (· * ·) (gateEmbedding g) (1 : Matrix (Anc k) (Anc k) ℂ)))
    rw [listMatrix_cons, listMatrix_deferGates k pad, gateEmbedding_mapGate_shiftReg,
      padMatrix_le_reg k pad, idleT_mul, map_mul]
  | .meas i t f, pad => by
    have hne : shiftReg (le_reg (.meas i t f) pad) i ≠ nodeQubit i t f pad := by
      intro e; have := congrArg Fin.val e; simp only [shiftReg, nodeQubit] at this; omega
    have h₀ : ∀ g ∈ (deferGates f (pad + 1 + t.measCount)).map
        (mapGate (shiftReg (le_f i t f pad))), Avoids (nodeQubit i t f pad) g := by
      intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact avoids_mapGate_shiftReg _ _ _ fun hlt =>
        deferGates_avoids f _ g' hg' _ (by simp [nodeQubit]) (by simp [nodeQubit]; omega)
    have h₁ : ∀ g ∈ (deferGates t (pad + 1)).map
        (mapGate (shiftReg (le_t i t f pad))), Avoids (nodeQubit i t f pad) g := by
      intro g hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact avoids_mapGate_shiftReg _ _ _ fun hlt =>
        deferGates_avoids t _ g' hg' _ (by simp [nodeQubit]) (by simp [nodeQubit])
    show listMatrix (Gate.CNOT (shiftReg (le_reg (.meas i t f) pad) i) (nodeQubit i t f pad) ::
        branchGates (nodeQubit i t f pad)
          ((deferGates f (pad + 1 + t.measCount)).map (mapGate (shiftReg (le_f i t f pad))))
          ((deferGates t (pad + 1)).map (mapGate (shiftReg (le_t i t f pad))))) =
      Matrix.reindexAlgEquiv ℂ ℂ (regPadEquiv (.meas i t f) pad).symm
        (idleT (A := Anc (XQPL.meas i t f)) (H := Fin (2 ^ pad))
          (ctrlB (deferU t) (deferU f) * measRec i (Anc t × Anc f)))
    rw [listMatrix_cons, listMatrix_branchGates h₀ h₁, listMatrix_map_shiftReg,
      listMatrix_map_shiftReg, listMatrix_deferGates f, listMatrix_deferGates t, padMatrix_le_t,
      padMatrix_le_f, gateEmbedding_CNOT hne, ctrlMatrix, branchMatrix, embedGate1_nodeQubit,
      embedGate1_nodeQubit, embedGate1_nodeQubit, embedGate1_shiftReg, embedGate1_shiftReg,
      padMatrix_le_reg, padMatrix_le_reg, ← branch_eq_ctrlB, ← cnot_eq_measRec]
    exact reindex_idleT_node _ _ _ _ _ _ _ _

/-- The matrix of `deferGates p 0` is `deferU p` along `regEquiv p`. -/
theorem listMatrix_deferGates_zero (p : QPL n α) :
    listMatrix (deferGates p 0) =
      Matrix.reindex (regEquiv p).symm (regEquiv p).symm (deferU p) := by
  rw [listMatrix_deferGates]
  ext x y
  obtain ⟨⟨s, a⟩, rfl⟩ := (regEquiv p).symm.surjective x
  obtain ⟨⟨s', a'⟩, rfl⟩ := (regEquiv p).symm.surjective y
  have hx : ∀ s a, (regEquiv p).symm (s, a) = (regPadEquiv p 0).symm ((s, ⟨0, by simp⟩), a) :=
    fun s a => Fin.ext (by rw [regEquiv_symm_val, regPadEquiv_symm_val]; simp)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, hx, hx, reindexAlgEquiv_apply_apply, idleT_apply]
  simp

/-- The deferred unitary `deferU p` on the basis of `n + p.measCount` qubits. -/
def deferUnitary (p : QPL n α) : Matrix.unitaryGroup (Fin (2 ^ (n + p.measCount))) ℂ :=
  ⟨Matrix.reindex (regEquiv p).symm (regEquiv p).symm (deferU p), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      deferU_mul_conjTranspose, Matrix.submatrix_one_equiv]⟩

/-- **The deferred-measurement circuit.** `deferCirc p` denotes the unitary channel of
    `deferU p`, read along `regEquiv p`. -/
theorem unitaryDenote_deferCirc (p : QPL n α) :
    unitaryDenote (deferCirc p) = unitaryChannel (deferUnitary p) := by
  rw [deferCirc, unitaryDenote_ofList]
  congr 1
  exact Subtype.ext (listMatrix_deferGates_zero p)

/-! ## The compiler theorem -/

/-- The projector `|0…0⟩⟨0…0|` on `k` qubits. -/
def zeroProj (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.of fun c c' => if c.val = 0 ∧ c'.val = 0 then 1 else 0

/-- The input state `ρ ⊗ |0…0⟩⟨0…0|` of the deferred circuit: the register in `ρ`, every
    ancilla qubit in `|0⟩`. -/
def ancInit (p : QPL n α) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + p.measCount))) (Fin (2 ^ (n + p.measCount))) ℂ :=
  Matrix.reindex (catEquiv n p.measCount) (catEquiv n p.measCount)
    (Matrix.kroneckerMap (· * ·) ρ (zeroProj p.measCount))

theorem ancEquiv_symm_val_eq_zero_iff (p : QPL n α) (a : Anc p) :
    ((ancEquiv p).symm a).val = 0 ↔ a = ancZero p := by
  constructor
  · intro h
    apply (ancEquiv p).symm.injective
    exact Fin.ext (h.trans (ancEquiv_symm_ancZero_val p).symm)
  · rintro rfl
    exact ancEquiv_symm_ancZero_val p

/-- Along `regEquiv p`, the input `ancInit p ρ` is `ρ ⊗ |0⟩⟨0|` at the all-`|0⟩` ancilla
    configuration. -/
theorem reindex_ancInit (p : QPL n α) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix.reindex (regEquiv p) (regEquiv p) (ancInit p ρ) =
      ancEmbed (ancZero p) * ρ * (ancEmbed (ancZero p))ᴴ := by
  rw [ancEmbed_conj]
  ext ⟨s, a⟩ ⟨s', a'⟩
  have hx : ∀ s a, (regEquiv p).symm (s, a) = catEquiv n p.measCount (s, (ancEquiv p).symm a) :=
    fun _ _ => rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hx, ancInit, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, zeroProj, Matrix.of_apply, ancEquiv_symm_val_eq_zero_iff]

/-- The output of the circuit on `ancInit p ρ`, read along `regEquiv p`, is the deferred
    unitary applied to `ρ ⊗ |0⟩⟨0|`. -/
theorem reindex_unitaryDenote_deferCirc (p : QPL n α) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix.reindex (regEquiv p) (regEquiv p)
        ((unitaryDenote (deferCirc p)).branch () (ancInit p ρ)) =
      deferU p * (ancEmbed (ancZero p) * ρ * (ancEmbed (ancZero p))ᴴ) * (deferU p)ᴴ := by
  rw [unitaryDenote_deferCirc, ← reindex_ancInit]
  show Matrix.reindex _ _ (conjugate (Matrix.reindex (regEquiv p).symm (regEquiv p).symm
    (deferU p)) (ancInit p ρ)) = _
  rw [conjugate_apply, ← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_mul, map_mul]
  simp [Matrix.coe_reindexAlgEquiv]

open Classical in
/-- **Deferred measurement compiled to a circuit, outcome by outcome.** Outcome `x` of
    `p.denote` on `ρ` is the sum, over the ancilla configurations `a` with
    `ancOut p a = some x`, of the ancilla blocks of the circuit `deferCirc p` applied to
    `ρ ⊗ |0…0⟩⟨0…0|`. -/
theorem denote_branch_eq_deferCirc (p : QPL n α) (x : α)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    p.denote.branch x ρ = ∑ a : Anc p, if ancOut p a = some x then
      ancBlock a (Matrix.reindex (regEquiv p) (regEquiv p)
        ((unitaryDenote (deferCirc p)).branch () (ancInit p ρ))) else 0 := by
  rw [reindex_unitaryDenote_deferCirc, denote_branch_eq_deferU]

/-- **Deferred measurement compiled to a circuit, outcomes discarded.** For a program
    without `fail`, the sum over outcomes of `p.denote` on `ρ` is the partial trace over
    the ancilla qubits of the circuit `deferCirc p` applied to `ρ ⊗ |0…0⟩⟨0…0|`. -/
theorem sum_denote_branch_eq_deferCirc [Fintype α] (p : QPL n α) (hp : noFail p)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ∑ x, p.denote.branch x ρ =
      ancTrace (Matrix.reindex (regEquiv p) (regEquiv p)
        ((unitaryDenote (deferCirc p)).branch () (ancInit p ρ))) := by
  rw [reindex_unitaryDenote_deferCirc, sum_denote_branch_eq_ancTrace p hp]

theorem ancInit_eq_reindex (p : QPL n α) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ancInit p ρ = Matrix.reindex (regEquiv p).symm (regEquiv p).symm
      (ancEmbed (ancZero p) * ρ * (ancEmbed (ancZero p))ᴴ) := by
  rw [← reindex_ancInit]
  simp

end Deferral

open Deferral

open Classical in
/-- A deferred measurement of `p`: a circuit on the register and `numAncillae` ancilla
    qubits, a reading `regEquiv` of its basis as a register index and an ancilla
    configuration of `p`, and the statement that outcome `x` of `p.denote` on `ρ` is the
    sum of the ancilla blocks, over the configurations with outcome `x`, of the circuit
    applied to `ρ ⊗ |0⟩⟨0|` at the all-`|0⟩` configuration. -/
structure DeferredMeasurement {n : ℕ} {α : Type} (p : QPL n α) where
  /-- Number of ancilla qubits. -/
  numAncillae : ℕ
  /-- The circuit on the register and the ancillas. -/
  circuit : Circuit (n + numAncillae)
  /-- The basis of the circuit as a register index and an ancilla configuration. -/
  regEquiv : Fin (2 ^ (n + numAncillae)) ≃ Fin (2 ^ n) × Anc p
  /-- The ancilla blocks of the circuit output give the outcomes of `p.denote`. -/
  correct : ∀ (x : α) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    p.denote.branch x ρ = ∑ a : Anc p, if ancOut p a = some x then
      ancBlock a (Matrix.reindex regEquiv regEquiv ((unitaryDenote circuit).branch ()
        (Matrix.reindex regEquiv.symm regEquiv.symm
          (ancEmbed (ancZero p) * ρ * (ancEmbed (ancZero p))ᴴ)))) else 0

/-- The deferred measurement of `p` by the circuit `deferCirc p`, one ancilla qubit per
    measurement node. -/
def mkDeferredMeasurement {n : ℕ} {α : Type} (p : QPL n α) : DeferredMeasurement p where
  numAncillae := p.measCount
  circuit := deferCirc p
  regEquiv := regEquiv p
  correct x ρ := by
    rw [← ancInit_eq_reindex]
    exact denote_branch_eq_deferCirc p x ρ

theorem mkDeferredMeasurement_numAncillae {n : ℕ} {α : Type} (p : QPL n α) :
    (mkDeferredMeasurement p).numAncillae = p.measCount := rfl

/-- A circuit with the same channel as the circuit of a deferred measurement is again a
    deferred measurement of the same program. -/
def DeferredMeasurement.withCircuit {n : ℕ} {α : Type} {p : QPL n α}
    (dm : DeferredMeasurement p) (c : Circuit (n + dm.numAncillae))
    (hc : unitaryDenote c = unitaryDenote dm.circuit) : DeferredMeasurement p where
  numAncillae := dm.numAncillae
  circuit := c
  regEquiv := dm.regEquiv
  correct x ρ := by
    rw [hc]
    exact dm.correct x ρ
end CatCrypt.Quantum.QPL
