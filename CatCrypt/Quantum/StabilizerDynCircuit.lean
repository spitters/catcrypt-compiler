/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.StabilizerMeasure
public import CatCrypt.Quantum.DynCircuitRel

/-!
# Gottesman–Knill for Clifford dynamic circuits

A dynamic circuit is Clifford when its gates are Clifford gates and it has no loop; measurements,
resets and classically controlled branches are allowed. The stabilizer simulator runs such a
circuit on a tableau and a classical register: gates update the tableau, a measurement runs the
tableau measurement and writes its outcome into the register, a reset measures and applies `X`
on outcome `|1⟩`, and a branch reads the register. On the state of a valid tableau, every branch
of the denotation of the circuit at a final register is the weighted sum of the states of the
simulator runs ending in that register; the trace of the branch, the probability of the final
register, is the total weight of those runs. The induction on the circuit composes the gate
theorem `Tableau.state_applyGate` and the measurement theorem
`Tableau.measQubitPM_branch_state`, with the validity of every intermediate tableau.

## Main definitions

* `DCircuit.IsClifford` — Clifford gates, measurement, reset, conditionals; no loop.
* `DCircuit.simulate` — the stabilizer simulator of a dynamic circuit.

## Main results

* `DCircuit.simulate_valid` — every run of the simulator from a valid tableau ends in a valid
  tableau.
* `DCircuit.denoteCP_branch_state_eq_simulate` — **Gottesman–Knill**: the branch of the
  denotation at a final register on a tableau state is the mixture of tableau states given by the
  simulator.
* `DCircuit.trace_branch_state_eq_simulate` — the probability of a final register is the weight
  of the simulator runs ending in it.
* `Stabilizer.prob0_eq_measureZ` — one measurement after a Clifford gate list from `|0…0⟩`:
  the outcome probability `prob0` of `GottesmanKnillMeasure` is the weight of the simulator
  runs with outcome `0`.
* `Stabilizer.prob0_mem_simulate` — that probability is `0`, `1/2` or `1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity

noncomputable section

namespace CatCrypt.Quantum

open CatCrypt.Quantum.GottesmanKnill CatCrypt.Quantum.Stabilizer

variable {n m : ℕ}

namespace DCircuit

/-- Clifford dynamic circuits: Clifford gates, measurement, reset, conditionals; no loop. -/
def IsClifford : DCircuit n m → Prop
  | .skip => True
  | .gate g => GottesmanKnill.IsClifford g
  | .seq c₁ c₂ => c₁.IsClifford ∧ c₂.IsClifford
  | .measure _ _ => True
  | .reset _ => True
  | .ifBit _ c₁ c₂ => c₁.IsClifford ∧ c₂.IsClifford
  | .whileBit _ _ => False
  | .assign _ => True

/-- **The stabilizer simulator** of a dynamic circuit. -/
def simulate {M : Type → Type} [CoinMonad M] :
    DCircuit n m → Tableau n × CReg m → M (Tableau n × CReg m)
  | .skip, ts => pure ts
  | .gate g, (t, s) => do
    let t' ← applyGateM g t
    pure (t', s)
  | .seq c₁ c₂, ts => do
    let ts' ← c₁.simulate ts
    c₂.simulate ts'
  | .measure i b, (t, s) => do
    let (r, t') ← t.measureZ i
    pure (t', Function.update s b r)
  | .reset i, (t, s) => do
    let (r, t') ← t.measureZ i
    if r then do
      let t'' ← applyGateM (.X i) t'
      pure (t'', s)
    else pure (t', s)
  | .ifBit b c₁ c₂, (t, s) => if s b then c₁.simulate (t, s) else c₂.simulate (t, s)
  | .whileBit _ _, ts => pure ts
  | .assign f, (t, s) => pure (t, f s)

end DCircuit

/-! ## Weighted runs -/

theorem WList.runs_pure {α : Type} (a : α) : (pure a : WList α).runs = [(1, a)] := rfl

theorem WList.runs_bind {α β : Type} (m : WList α) (f : α → WList β) :
    (m >>= f).runs = m.runs.flatMap fun p => (f p.2).runs.map fun q => (p.1 * q.1, q.2) := rfl

theorem WList.mix_pure {α : Type} (a : α) (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    WList.mix (pure a : WList α) f = f a := by
  simp [WList.mix, WList.runs_pure]

theorem list_sum_flatMap {α : Type} (l : List α)
    (g : α → List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem WList.mix_bind {α β : Type} (m : WList α) (k : α → WList β)
    (f : β → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    WList.mix (m >>= k) f = (m.runs.map fun p => ((p.1 : ℚ) : ℂ) • WList.mix (k p.2) f).sum := by
  simp only [WList.mix, WList.runs_bind, List.map_flatMap, list_sum_flatMap, List.map_map,
    Function.comp_def, Rat.cast_mul, mul_smul, List.smul_sum]

theorem WList.mix_eq_sum_runs {α : Type} (m : WList α)
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    WList.mix m f = (m.runs.map fun p => ((p.1 : ℚ) : ℂ) • f p.2).sum := rfl

theorem WList.mix_map {α β : Type} (m : WList α) (k : α → β)
    (f : β → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    WList.mix (m >>= fun a => pure (k a)) f = WList.mix m (fun a => f (k a)) := by
  rw [WList.mix_bind]
  simp [WList.mix, WList.runs_pure]

theorem applyGateM_runs (g : Gate n) (t : Tableau n) :
    (applyGateM (M := WList) g t).runs = [(1, t.applyGate g)] := by
  simp only [applyGateM, WList.runs_bind, CoinMonad.tick, WList.runs_pure, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
  norm_num

theorem linearMap_mix {α : Type}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (m : WList α) (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    B (WList.mix m f) = WList.mix m fun a => B (f a) := by
  simp only [WList.mix_eq_sum_runs, map_list_sum, List.map_map, Function.comp_def, map_smul]

theorem sum_mix {α ι : Type} [Fintype ι] (m : WList α)
    (F : ι → α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ∑ u, WList.mix m (F u) = WList.mix m fun a => ∑ u, F u a := by
  simp only [WList.mix_eq_sum_runs]
  induction m.runs with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.smul_sum]

theorem ite_mix {α : Type} (c : Prop) [Decidable c] (m : WList α)
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (if c then WList.mix m f else 0) = WList.mix m fun r => if c then f r else 0 := by
  split_ifs
  · rfl
  · simp [WList.mix_eq_sum_runs]

theorem mix_congr {α : Type} (m : WList α) {f g : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ r ∈ m.runs, f r.2 = g r.2) : WList.mix m f = WList.mix m g := by
  simp only [WList.mix_eq_sum_runs]
  congr 1
  exact List.map_congr_left fun r hr => by rw [h r hr]

theorem qpure_branch (a b : CReg m) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (QComp.qpure a : QComp (2 ^ n) (CReg m)).branch b ρ = if b = a then ρ else 0 := by
  simp only [QComp.qpure]
  split_ifs <;> simp

theorem qpure_unit_branch (u : Unit) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (QComp.qpure () : QComp (2 ^ n) Unit).branch u ρ = ρ := by
  simp [QComp.qpure]

theorem denoteGateU_branch (g : Gate n) (u : Unit) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (denoteGateU g).branch u ρ = gateEmbedding g * ρ * (gateEmbedding g)ᴴ := by
  rw [DCircuitRel.denoteGateU_eq_ofKraus, QComp.ofKraus_branch]

theorem measQubit_branch (i : Fin n) (r : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (QPL.QPL.measQubit i).branch r ρ
      = (QPL.QPL.measQubitPM i).op r * ρ * (QPL.QPL.measQubitPM i).op r := by
  rw [DCircuitRel.measQubit_eq_ofKraus, QComp.ofKraus_branch, (QPL.QPL.measQubitPM i).self_adjoint]

namespace DCircuit

/-- **Validity of the runs.** Every run of the simulator of a Clifford circuit from a valid
    tableau ends in a valid tableau. -/
theorem simulate_valid : ∀ (c : DCircuit n m), c.IsClifford → ∀ (t : Tableau n) (s : CReg m),
    t.Valid → ∀ r ∈ (c.simulate (M := WList) (t, s)).runs, r.2.1.Valid
  | .skip, _, t, s, ht, r, hr => by
    rw [simulate, WList.runs_pure, List.mem_singleton] at hr
    subst hr
    exact ht
  | .gate g, hc, t, s, ht, r, hr => by
    simp only [simulate, WList.runs_bind, applyGateM_runs, WList.runs_pure, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ht.applyGate hc
  | .seq c₁ c₂, hc, t, s, ht, r, hr => by
    simp only [simulate, WList.runs_bind, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    exact simulate_valid c₂ hc.2 p.2.1 p.2.2 (simulate_valid c₁ hc.1 t s ht p hp) q hq
  | .measure i b, _, t, s, ht, r, hr => by
    simp only [simulate, WList.runs_bind, WList.runs_pure, List.mem_flatMap, List.map_cons,
      List.map_nil, List.mem_singleton] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    exact ht.measureZ i p hp
  | .reset i, _, t, s, ht, r, hr => by
    simp only [simulate, WList.runs_bind, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    have hv := ht.measureZ i p hp
    cases hb : p.2.1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, WList.runs_pure, List.mem_singleton] at hq
      subst hq
      exact hv
    · simp only [hb, ↓reduceIte, WList.runs_bind, applyGateM_runs, WList.runs_pure,
        List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
        List.mem_singleton] at hq
      subst hq
      exact hv.applyGate (g := Gate.X i) trivial
  | .ifBit b c₁ c₂, hc, t, s, ht, r, hr => by
    rw [simulate] at hr
    split at hr
    · exact simulate_valid c₁ hc.1 t s ht r hr
    · exact simulate_valid c₂ hc.2 t s ht r hr
  | .whileBit _ _, hc, _, _, _, _, _ => hc.elim
  | .assign f, _, t, s, ht, r, hr => by
    rw [simulate, WList.runs_pure, List.mem_singleton] at hr
    subst hr
    exact ht

/-- **Gottesman–Knill for dynamic circuits.** On the state of a valid tableau, the branch of the
    denotation of a Clifford dynamic circuit at the final register `s'` is the weighted sum of
    the states of the simulator runs ending in `s'`. -/
theorem denoteCP_branch_state_eq_simulate : ∀ (c : DCircuit n m), c.IsClifford →
    ∀ (t : Tableau n), t.Valid → ∀ (s s' : CReg m),
      (c.denoteCP s).toQComp.branch s' t.state
        = WList.mix (c.simulate (M := WList) (t, s)) fun r => if r.2 = s' then r.1.state else 0
  | .skip, _, t, _, s, s' => by
    rw [simulate, WList.mix_pure, denoteCP, CPComp.toQComp_qpure, qpure_branch]
    simp only [eq_comm]
  | .gate g, hc, t, _, s, s' => by
    simp only [denoteCP, CPComp.toQComp_qbind, cpGate_toQComp, CPComp.toQComp_qpure,
      RelationalWP.qbind_branch_eq_sum, Fintype.sum_unique, qpure_branch, denoteGateU_branch,
      Tableau.state_applyGate hc, simulate, WList.mix_bind, applyGateM_runs, WList.mix_pure,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_one, one_smul]
    simp only [eq_comm]
  | .seq c₁ c₂, hc, t, ht, s, s' => by
    simp only [denoteCP, CPComp.toQComp_qbind, RelationalWP.qbind_branch_eq_sum]
    rw [show (fun u => (c₂.denoteCP u).toQComp.branch s' ((c₁.denoteCP s).toQComp.branch u t.state))
        = fun u => (c₂.denoteCP u).toQComp.branch s'
          (WList.mix (c₁.simulate (M := WList) (t, s)) fun r => if r.2 = u then r.1.state else 0)
        from funext fun u => by rw [denoteCP_branch_state_eq_simulate c₁ hc.1 t ht s u]]
    simp only [linearMap_mix, sum_mix, simulate, WList.mix_bind]
    rw [WList.mix_eq_sum_runs]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [← denoteCP_branch_state_eq_simulate c₂ hc.2 r.2.1 (simulate_valid c₁ hc.1 t s ht r hr)
      r.2.2 s']
    simp only [apply_ite, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  | .measure i b, _, t, ht, s, s' => by
    simp only [denoteCP, CPComp.toQComp_qbind, cpMeasQubit_toQComp, CPComp.toQComp_qpure,
      RelationalWP.qbind_branch_eq_sum, qpure_branch, measQubit_branch,
      Tableau.measQubitPM_branch_state ht, simulate, WList.mix_bind, WList.mix_pure, ite_mix,
      sum_mix]
    rw [WList.mix_eq_sum_runs]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    congr 1
    rw [Fintype.sum_bool]
    cases r.2.1 <;> simp [eq_comm]
  | .reset i, _, t, ht, s, s' => by
    simp only [denoteCP, cpReset, CPComp.toQComp_qbind, cpMeasQubit_toQComp, CPComp.toQComp_qpure,
      RelationalWP.qbind_branch_eq_sum, Fintype.sum_unique, qpure_branch, measQubit_branch,
      Tableau.measQubitPM_branch_state ht, linearMap_mix, sum_mix, simulate, WList.mix_bind]
    rw [WList.mix_eq_sum_runs]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    congr 1
    rw [Fintype.sum_bool]
    cases hb : r.2.1
    · simp only [↓reduceIte, map_zero, Bool.false_eq_true, CPComp.toQComp_qpure,
        qpure_unit_branch, zero_add, WList.mix_pure]
      simp only [eq_comm]
    · simp only [↓reduceIte, cpGate_toQComp, denoteGateU_branch, Bool.false_eq_true,
        WList.mix_bind, applyGateM_runs, WList.mix_pure, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Rat.cast_one, one_smul, CPComp.toQComp_qpure,
        Tableau.state_applyGate (g := Gate.X i) trivial]
      simp [eq_comm, qpure_unit_branch]
  | .ifBit b c₁ c₂, hc, t, ht, s, s' => by
    cases hsb : s b
    · simpa only [denoteCP, simulate, hsb, Bool.false_eq_true, ↓reduceIte] using
        denoteCP_branch_state_eq_simulate c₂ hc.2 t ht s s'
    · simpa only [denoteCP, simulate, hsb, ↓reduceIte] using
        denoteCP_branch_state_eq_simulate c₁ hc.1 t ht s s'
  | .whileBit _ _, hc, _, _, _, _ => hc.elim
  | .assign f, _, t, _, s, s' => by
    rw [simulate, WList.mix_pure, denoteCP, CPComp.toQComp_qpure, qpure_branch]
    simp only [eq_comm]


theorem trace_mix {α : Type} (m : WList α) (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (WList.mix m f).trace = (m.runs.map fun r => ((r.1 : ℚ) : ℂ) * (f r.2).trace).sum := by
  simp only [WList.mix_eq_sum_runs, Matrix.trace_list_sum, List.map_map, Function.comp_def,
    Matrix.trace_smul, smul_eq_mul]

/-- **Outcome distribution.** The probability of the final register `s'`, the trace of the branch
    of the denotation on a tableau state, is the weight of the simulator runs ending in `s'`. -/
theorem trace_branch_state_eq_simulate {c : DCircuit n m} (hc : c.IsClifford) {t : Tableau n}
    (ht : t.Valid) (s s' : CReg m) :
    ((c.denoteCP s).toQComp.branch s' t.state).trace
      = ((c.simulate (M := WList) (t, s)).runs.map fun r =>
          if r.2.2 = s' then ((r.1 : ℚ) : ℂ) else 0).sum := by
  rw [denoteCP_branch_state_eq_simulate c hc t ht s s', trace_mix]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  split_ifs
  · rw [(simulate_valid c hc t s ht r hr).trace_state, mul_one]
  · rw [Matrix.trace_zero, mul_zero]

end DCircuit

/-! ## One measurement after a Clifford gate list -/

namespace Stabilizer

open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons)

/-- The tableau after a gate list, head gate first. -/
def Tableau.applyGates (C : List (Gate n)) (t : Tableau n) : Tableau n :=
  C.foldl (fun t g => t.applyGate g) t

theorem Tableau.Valid.applyGates : ∀ {C : List (Gate n)}, (∀ g ∈ C, IsClifford g) →
    ∀ {t : Tableau n}, t.Valid → (t.applyGates C).Valid
  | [], _, _, ht => ht
  | g :: C, hC, _, ht =>
    Tableau.Valid.applyGates (C := C) (fun g' hg' => hC g' (List.mem_cons_of_mem g hg'))
      (ht.applyGate (hC g List.mem_cons_self))

theorem Tableau.state_applyGates : ∀ {C : List (Gate n)}, (∀ g ∈ C, IsClifford g) →
    ∀ t : Tableau n, listMatrix C * t.state * (listMatrix C)ᴴ = (t.applyGates C).state
  | [], _, t => by simp [listMatrix_nil, Tableau.applyGates]
  | g :: C, hC, t => by
    rw [listMatrix_cons, Matrix.conjTranspose_mul]
    calc listMatrix C * gateEmbedding g * t.state * ((gateEmbedding g)ᴴ * (listMatrix C)ᴴ)
        = listMatrix C * (gateEmbedding g * t.state * (gateEmbedding g)ᴴ) * (listMatrix C)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Tableau.state_applyGate (hC g List.mem_cons_self),
            Tableau.state_applyGates (fun g' hg' => hC g' (List.mem_cons_of_mem g hg'))]
          rfl

theorem trace_mul_vecMulVec (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (u w : Fin (2 ^ n) → ℂ) :
    (A * Matrix.vecMulVec u w).trace = w ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The outcome probability of the simulator.** The probability of outcome `0` when qubit `i`
    of `U_C |0…0⟩` is measured, for a Clifford gate list `C`, is the weight of the runs of the
    tableau measurement with outcome `0`. -/
theorem prob0_eq_measureZ {C : List (Gate n)} (hC : ∀ g ∈ C, IsClifford g) (i : Fin n) :
    GottesmanKnillMeasure.prob0 C i
      = ((((Tableau.init n).applyGates C).measureZ (M := WList) i).runs.map fun r =>
          if r.2.1 = false then ((r.1 : ℚ) : ℝ) else 0).sum := by
  set t := (Tableau.init n).applyGates C
  have ht : t.Valid := Tableau.Valid.applyGates hC Tableau.Valid.init
  set v := listMatrix C *ᵥ Pi.single (GottesmanKnillMeasure.z0 n) 1
  have hρ : t.state = Matrix.vecMulVec v (star v) := by
    rw [← Tableau.state_applyGates hC, Tableau.state_init]
    ext a b
    simp [v, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.single_apply,
      Matrix.conjTranspose_apply, ite_and, Finset.sum_ite_eq]
  have hP := Tableau.measQubitPM_branch_state ht i false
  have htr := congrArg Matrix.trace hP
  rw [DCircuit.trace_mix, Matrix.trace_mul_cycle, (QPL.QPL.measQubitPM i).idempotent, hρ,
    trace_mul_vecMulVec] at htr
  have hP0 : (QPL.QPL.measQubitPM i).op false = embedGate1 n i ControlledGates.proj0 := rfl
  rw [GottesmanKnillMeasure.prob0, ← hP0, htr]
  rw [show ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum from fun l =>
    map_list_sum Complex.reAddGroupHom l]
  simp only [List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  split_ifs with h
  · rw [(ht.measureZ i r hr).trace_state, mul_one, Complex.ratCast_re]
  · simp

/-- **The outcome probability of a Clifford gate list is `0`, `1/2` or `1`**, from the two
    branches of the tableau measurement. -/
theorem prob0_mem_simulate {C : List (Gate n)} (hC : ∀ g ∈ C, IsClifford g) (i : Fin n) :
    GottesmanKnillMeasure.prob0 C i = 0 ∨ GottesmanKnillMeasure.prob0 C i = 1 / 2 ∨
      GottesmanKnillMeasure.prob0 C i = 1 := by
  rw [prob0_eq_measureZ hC]
  cases hp : ((Tableau.init n).applyGates C).pivot i with
  | some p =>
    rw [Tableau.measureZ_runs_some hp]
    right; left
    norm_num
  | none =>
    rw [Tableau.measureZ_runs_none hp]
    cases ((Tableau.init n).applyGates C).detOutcome i <;> norm_num

end Stabilizer

end CatCrypt.Quantum
