/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.ZXStage

/-!
# The compile bound up to a global phase

A stage that preserves only the unitary channel (`unitaryDenote`) records no global phase, so
it is not shown to satisfy `QrunchRound.StageBound`. `StageBoundEx` is the stage bound with the
phase existentially quantified, and the round, iteration and compile theorems of
`QrunchRound` hold for it with the phase existentially quantified.

Two unitaries with the same conjugation channel differ by a scalar of modulus one
(`exists_phase_of_conjugate_eq`): the quotient `V⁻¹ U` commutes with every matrix unit, so it is
scalar (`Matrix.mem_range_scalar_iff_commute_single'`), and a scalar relating two unitaries has
modulus one. A stage behind a channel-preserving pass therefore satisfies `StageBoundEx`
(`stageBoundEx_comp_channel`). The ZX stages of levels `2` and `2r` are instances.

## Main definitions

* `StageBoundEx` — the stage bound up to an unrecorded global phase.

## Main results

* `exists_phase_of_mul_mul_conjTranspose_eq`, `exists_phase_of_conjugate_eq` — equal
  conjugation channels give a unit scalar.
* `exists_phase_circuitUnitary_of_unitaryDenote_eq` — the same at circuits.
* `stageBoundEx_comp_channel` — a stage behind a channel-preserving pass.
* `exists_phase_norm_compileQGates_sub_le` — the compile theorem up to some global phase.
* `stageBoundEx_zxStage_l2`, `stageBoundEx_zxStage_l2r`,
  `exists_phase_norm_compileQGates_zxStage_l2_sub_le` — the ZX instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.ZXStagePhase

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.OpenQASMImport (QGate lowerQ)
open CatCrypt.Quantum.Qelib (qelibListMatrix listPhase Distinct)
open CatCrypt.Quantum.QrunchBasis (NoRz)
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.Dialect (Objective)
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.Optimization.ZXStage
open CatCrypt.Quantum.Benchmark.QrunchCompile (Level levelStage stageBound_levelStage_l2
  stageBound_levelStage_l2r)
open scoped Matrix Matrix.Norms.L2Operator

variable {n : ℕ}

/-! ## Equal conjugation channels give a unit scalar -/

/-- **Two unitary matrices with the same conjugation differ by a global phase.** If
`u ρ uᴴ = v ρ vᴴ` for every `ρ`, then `u = e^{iθ} • v` for some real `θ`. -/
theorem exists_phase_of_mul_mul_conjTranspose_eq {d : ℕ} [NeZero d]
    {u v : Matrix (Fin d) (Fin d) ℂ} (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hv : v ∈ Matrix.unitaryGroup (Fin d) ℂ) (h : ∀ ρ, u * ρ * uᴴ = v * ρ * vᴴ) :
    ∃ θ : ℝ, u = Complex.exp (Complex.I * (θ : ℂ)) • v := by
  have hV1 : vᴴ * v = 1 := by
    grind only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hV2 : v * vᴴ = 1 := by grind only [Matrix.mem_unitaryGroup_iff]
  have hU1 : uᴴ * u = 1 := by
    grind only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hUV : u = v * (vᴴ * u) := by
    rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  have hconj : ∀ ρ, (vᴴ * u) * ρ * (vᴴ * u)ᴴ = ρ := by
    intro ρ
    calc (vᴴ * u) * ρ * (vᴴ * u)ᴴ = vᴴ * (u * ρ * uᴴ) * v := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = vᴴ * (v * ρ * vᴴ) * v := by rw [h ρ]
      _ = ρ := by
          simp only [← Matrix.mul_assoc, hV1, Matrix.one_mul]
          rw [Matrix.mul_assoc, hV1, Matrix.mul_one]
  have hWW : (vᴴ * u)ᴴ * (vᴴ * u) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc v, hV2, Matrix.one_mul, hU1]
  have hcomm : ∀ ρ, Commute ρ (vᴴ * u) := by
    intro ρ
    change ρ * (vᴴ * u) = (vᴴ * u) * ρ
    calc ρ * (vᴴ * u) = ((vᴴ * u) * ρ * (vᴴ * u)ᴴ) * (vᴴ * u) := by rw [hconj]
      _ = (vᴴ * u) * ρ * ((vᴴ * u)ᴴ * (vᴴ * u)) := by simp only [Matrix.mul_assoc]
      _ = (vᴴ * u) * ρ := by rw [hWW, Matrix.mul_one]
  obtain ⟨s, hs⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => hcomm _
  have hUs : u = s • v := by
    rw [hUV, ← hs]
    rw [Matrix.scalar_apply, Matrix.smul_eq_mul_diagonal]
  have hn : s * (starRingEnd ℂ) s = 1 :=
    ZXBridge.mul_conj_eq_one_of_unitary_smul s hu hv hUs
  have hnorm : ‖s‖ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hn
    norm_cast at hn
    nlinarith [norm_nonneg s]
  refine ⟨Complex.arg s, ?_⟩
  rw [hUs]
  congr 1
  have he := Complex.norm_mul_exp_arg_mul_I s
  rw [hnorm] at he
  rw [mul_comm]
  simpa using he.symm

/-- **Two unitaries with the same conjugation channel differ by a global phase.** -/
theorem exists_phase_of_conjugate_eq {d : ℕ} [NeZero d] (U V : Matrix.unitaryGroup (Fin d) ℂ)
    (h : conjugate (U : Matrix (Fin d) (Fin d) ℂ) = conjugate (V : Matrix (Fin d) (Fin d) ℂ)) :
    ∃ θ : ℝ, (U : Matrix (Fin d) (Fin d) ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) • (V : Matrix (Fin d) (Fin d) ℂ) :=
  exists_phase_of_mul_mul_conjTranspose_eq U.2 V.2 fun ρ => LinearMap.congr_fun h ρ

/-- **Circuits with the same channel have unitaries that differ by a global phase.** -/
theorem exists_phase_circuitUnitary_of_unitaryDenote_eq {c c' : Circuit n}
    (h : unitaryDenote c' = unitaryDenote c) :
    ∃ θ : ℝ, (RoutingPerm.circuitUnitary c').val =
      Complex.exp (Complex.I * (θ : ℂ)) • (RoutingPerm.circuitUnitary c).val := by
  rw [RoutingPerm.unitaryDenote_eq_channel, RoutingPerm.unitaryDenote_eq_channel] at h
  exact exists_phase_of_conjugate_eq _ _ (congrArg (fun q => q.branch ()) h)

/-! ## The stage bound up to a global phase -/

/-- A stage satisfies its bound up to some global phase. -/
def StageBoundEx (stage : Circuit n → Resynth n) : Prop :=
  ∀ c, ∃ φ : ℝ, ‖listMatrix (stage c).out -
      Complex.exp (Complex.I * (φ : ℂ)) • (RoutingPerm.circuitUnitary c).val‖ ≤
    ((stage c).eps : ℝ)

/-- A stage with a recorded phase satisfies the bound up to some phase. -/
theorem stageBoundEx_of_stageBound {stage : Circuit n → Resynth n} (hS : StageBound stage) :
    StageBoundEx stage :=
  fun c => ⟨(stage c).phase, hS c⟩

/-- Errors of two approximations up to a phase add, and so do their phases. -/
theorem exists_norm_sub_exp_smul_trans {m : Type*} [Fintype m] [DecidableEq m]
    {A B C : Matrix m m ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ∃ φ : ℝ, ‖B - Complex.exp (Complex.I * (φ : ℂ)) • A‖ ≤ ε₁)
    (h₂ : ∃ φ : ℝ, ‖C - Complex.exp (Complex.I * (φ : ℂ)) • B‖ ≤ ε₂) :
    ∃ φ : ℝ, ‖C - Complex.exp (Complex.I * (φ : ℂ)) • A‖ ≤ ε₁ + ε₂ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨a + b, ?_⟩
  have h := norm_sub_smul_trans_le (Complex.norm_exp_I_mul_ofReal b) ha hb
  have he : Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * (a : ℂ)) =
      Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rwa [he] at h

/-- **A stage behind a pass that keeps the unitary channel** satisfies the bound up to some
phase. -/
theorem stageBoundEx_comp_channel {stage : Circuit n → Resynth n} {p : Circuit n → Circuit n}
    (hp : ∀ c, unitaryDenote (p c) = unitaryDenote c) (hS : StageBoundEx stage) :
    StageBoundEx fun c => stage (p c) := by
  intro c
  obtain ⟨φ, hφ⟩ := hS (p c)
  obtain ⟨θ, hθ⟩ := exists_phase_circuitUnitary_of_unitaryDenote_eq (hp c)
  refine ⟨θ + φ, ?_⟩
  have he : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [hθ, smul_smul, he] at hφ
  exact hφ

/-! ## Rounds, iteration and compile up to a global phase -/

/-- **The round theorem up to a phase.** -/
theorem exists_phase_norm_round_sub_le {stage : Circuit n → Resynth n} (hS : StageBoundEx stage)
    {qs : List (QGate n)} {o : RoundOut n} (h : QrunchRound.round stage qs = some o) :
    ∃ φ : ℝ, ‖qelibListMatrix o.out -
        Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix qs‖ ≤ (o.eps : ℝ) := by
  unfold QrunchRound.round at h
  dsimp only at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  simp only [List.all_eq_true, decide_eq_true_eq] at h1
  simp only [List.all_eq_true, Bool.not_eq_true'] at h2
  have hN : ∀ g ∈ (stage (Circuit.ofList (qs.flatMap lowerQ))).out, NoRz g :=
    fun g hg => noRz_of_isRealRz (by simpa using h2 g hg)
  have hb := qelibListMatrix_basisPasses _ hN
  obtain ⟨ψ, hs⟩ := hS (Circuit.ofList (qs.flatMap lowerQ))
  change ‖listMatrix _ - _ • listMatrix (qs.flatMap lowerQ)‖ ≤ _ at hs
  rw [Qelib.listMatrix_flatMap_lowerQ qs h1, smul_smul, ← Complex.exp_add] at hs
  clear h
  simp only
  rw [hb]
  set r := stage (Circuit.ofList (qs.flatMap lowerQ))
  set β := (basisPasses r.out).2
  refine ⟨β.toReal + ψ + (listPhase qs).toReal, ?_⟩
  have he : Complex.exp (Complex.I * ((β.toReal + ψ + (listPhase qs).toReal : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (β.toReal : ℂ)) *
        Complex.exp (Complex.I * (ψ : ℂ) + Complex.I * ((listPhase qs).toReal : ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [he, ← smul_smul, ← smul_sub, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact hs

/-- A round followed by rounds from its output, up to a phase: the bounds add. -/
theorem exists_phase_norm_finalOut_cons_sub_le {l : List (QGate n)} {o : RoundOut n}
    {rs : List (RoundOut n)}
    (h₁ : ∃ φ : ℝ, ‖qelibListMatrix o.out -
        Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix l‖ ≤ (o.eps : ℝ))
    (h₂ : ∃ φ : ℝ, ‖qelibListMatrix (finalOut o.out rs) -
        Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix o.out‖ ≤ (sumEps rs : ℝ)) :
    ∃ φ : ℝ, ‖qelibListMatrix (finalOut l (o :: rs)) -
        Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix l‖ ≤ (sumEps (o :: rs) : ℝ) := by
  obtain ⟨φ, h⟩ := exists_norm_sub_exp_smul_trans h₁ h₂
  exact ⟨φ, by simpa [finalOut, sumEps, Rat.cast_add] using h⟩

/-- The iteration theorem for the rounds after the first, up to a phase. -/
theorem exists_phase_norm_iterFrom_sub_le {stage : Circuit n → Resynth n}
    (hS : StageBoundEx stage) (k : ℕ) (l : List (QGate n)) (cost : Objective := .cx) :
    ∃ φ : ℝ, ‖qelibListMatrix (finalOut l (iterFrom stage k l cost)) -
        Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix l‖ ≤
      (sumEps (iterFrom stage k l cost) : ℝ) := by
  induction k generalizing l with
  | zero => exact ⟨0, by simp [iterFrom, finalOut, sumEps]⟩
  | succ k ih =>
    unfold iterFrom
    split
    · rename_i o ho
      split
      · exact exists_phase_norm_finalOut_cons_sub_le (exists_phase_norm_round_sub_le hS ho)
          (ih o.out)
      · exact ⟨0, by simp [finalOut, sumEps]⟩
    · exact ⟨0, by simp [finalOut, sumEps]⟩

/-- **The iteration theorem up to a phase.** -/
theorem exists_phase_norm_runRounds_sub_le {stage : Circuit n → Resynth n}
    (hS : StageBoundEx stage) (k : ℕ) (qs : List (QGate n)) (cost : Objective := .cx) :
    ∃ φ : ℝ, ‖qelibListMatrix (finalOut qs (runRounds stage k qs cost)) -
        Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix qs‖ ≤
      (sumEps (runRounds stage k qs cost) : ℝ) := by
  unfold runRounds
  split
  · rename_i o ho
    split
    · exact ⟨0, by simp [finalOut, sumEps, idRound]⟩
    · exact exists_phase_norm_finalOut_cons_sub_le (exists_phase_norm_round_sub_le hS ho)
        (exists_phase_norm_iterFrom_sub_le hS _ o.out cost)
  · exact ⟨0, by simp [finalOut, sumEps]⟩

/-- **The compile theorem up to some global phase.** For a run whose first round does not
refuse, the qelib1 matrix of the input is within the snap bound plus the sum of the bounds of
the rounds of the output permutation after some global phase times the qelib1 matrix of the
output. -/
theorem exists_phase_norm_compileQGates_sub_le {stage : Circuit n → Resynth n}
    (hS : StageBoundEx stage) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    (cost : Objective) (h : (compileQGates stage k elide snap qs cost).rounds ≠ []) :
    ∃ φ : ℝ, ‖qelibListMatrix qs -
        SwapElide.wireMatrix (compileQGates stage k elide snap qs cost).perm *
          (Complex.exp (Complex.I * (φ : ℂ)) •
            qelibListMatrix (compileQGates stage k elide snap qs cost).out)‖ ≤
      ((compileQGates stage k elide snap qs cost).snapEps +
        sumEps (compileQGates stage k elide snap qs cost).rounds : ℚ) := by
  simp only [compileQGates] at h ⊢
  set p := prepQ elide snap qs with hp
  set rs := runRounds stage k p.1 cost
  set e := (if elide then SwapElide.elideQ qs else (qs, 1)).1
  obtain ⟨θ, hR⟩ := exists_phase_norm_runRounds_sub_le hS k p.1 cost
  set c := Complex.exp (Complex.I * (θ : ℂ))
  have hP : ‖qelibListMatrix p.1 - qelibListMatrix e‖ ≤ (p.2.2 : ℝ) :=
    norm_prepQ_sub_le elide snap qs (distinct_of_runRounds_ne_nil h)
  have hU : SwapElide.wireMatrix p.2.1 ∈ unitary (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
    (Optimization.RoutingPerm.qubitPermUnitary _).prop
  refine ⟨-θ, ?_⟩
  have hc : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * c = 1 := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  have hn : ‖Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h2 : qelibListMatrix p.1 -
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • qelibListMatrix (finalOut p.1 rs) =
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) •
        (c • qelibListMatrix p.1 - qelibListMatrix (finalOut p.1 rs)) := by
    rw [smul_sub, smul_smul, hc, one_smul]
  rw [qelibListMatrix_eq_prepQ elide snap qs, ← mul_sub,
    CStarRing.norm_mem_unitary_mul _ hU, Rat.cast_add]
  calc _ ≤ ‖qelibListMatrix e - qelibListMatrix p.1‖ + ‖qelibListMatrix p.1 -
        Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • qelibListMatrix (finalOut p.1 rs)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      gcongr
      · rwa [norm_sub_rev]
      · rwa [h2, norm_smul, hn, one_mul, norm_sub_rev]

/-! ## The ZX stage -/

/-- **The ZX stage at level `2` satisfies the bound up to a global phase.** -/
theorem stageBoundEx_zxStage_l2 (r : Route) (fuel zxRounds : ℕ) (check tSafe : Bool) :
    StageBoundEx (zxStage (n := n) r fuel zxRounds .l2 check tSafe) :=
  stageBoundEx_comp_channel (stage := levelStage .l2 check tSafe) (p := r.run fuel zxRounds)
    (unitaryDenote_route_run r fuel zxRounds)
    (stageBoundEx_of_stageBound (stageBound_levelStage_l2 check tSafe))

/-- **The ZX stage at the checked level `2r` satisfies the bound up to a global phase.** -/
theorem stageBoundEx_zxStage_l2r (r : Route) (fuel zxRounds : ℕ) (tSafe : Bool) :
    StageBoundEx (zxStage (n := n) r fuel zxRounds .l2r true tSafe) :=
  stageBoundEx_comp_channel (stage := levelStage .l2r true tSafe) (p := r.run fuel zxRounds)
    (unitaryDenote_route_run r fuel zxRounds)
    (stageBoundEx_of_stageBound (stageBound_levelStage_l2r tSafe))

/-- **The ZX compile theorem at level `2`**, up to some global phase. -/
theorem exists_phase_norm_compileQGates_zxStage_l2_sub_le (r : Route) (fuel zxRounds : ℕ)
    (check tSafe : Bool) (k : ℕ) (elide snap : Bool) (qs : List (QGate n)) (cost : Objective)
    (h : (compileQGates (zxStage r fuel zxRounds .l2 check tSafe) k elide snap qs cost).rounds ≠
      []) :
    ∃ φ : ℝ, ‖qelibListMatrix qs - SwapElide.wireMatrix
          (compileQGates (zxStage r fuel zxRounds .l2 check tSafe) k elide snap qs cost).perm *
          (Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix
            (compileQGates (zxStage r fuel zxRounds .l2 check tSafe) k elide snap qs cost).out)‖ ≤
      ((compileQGates (zxStage r fuel zxRounds .l2 check tSafe) k elide snap qs cost).snapEps +
        sumEps (compileQGates (zxStage r fuel zxRounds .l2 check tSafe) k elide snap qs
          cost).rounds : ℚ) :=
  exists_phase_norm_compileQGates_sub_le (stageBoundEx_zxStage_l2 r fuel zxRounds check tSafe)
    k elide snap qs cost h

end CatCrypt.Quantum.Optimization.ZXStagePhase
