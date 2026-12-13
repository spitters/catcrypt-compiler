/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrispLang
public import CatCrypt.Quantum.QrunchRound
public import CatCrypt.Quantum.QrunchExport
public import CatCrypt.Quantum.XQPLEnv

/-!
# Compiling a program of the Qrisp-like language: soundness up to the optimizer's bound

A well-typed program `p` of `QrispLang` against a clean pool `anc` elaborates to the gate list
`elabGates p anc`. When that list has no real-angle `Rz`, the OpenQASM 2 text
`QrunchExport.exportQASM` reads back as `qelib1.inc` statements, which the whole run
`QrunchRound.compileQGates` of the optimizer takes. On the clean pool the output matrix of the
run, with its output wire permutation and the global phases of the export and of the rounds, is
within the bound of the run of the denotation `den p`.

## Main results

* `norm_compileQGates_sub_le_of_distinct` — the compile theorem for every run whose prepared
  statements have distinct operands, including a run with no round.
* `distinct_prepQ_of_emitted` — the prepared statements of an export have distinct operands.
* `norm_compile_export_sub_den_le` — on a clean pool the run on the exported program is within
  its bound of the denotation, in the `ℓ²` operator norm.
* `norm_compile_export_sub_listMatrix_le` — the same bound against the matrix of a gate list
  without the real-angle `Rz`.
* `noRz_elabGates` — a decidable condition on the program that excludes the real-angle `Rz`
  from the elaboration.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix invGates)
open CatCrypt.Quantum.AndLadder (cleanProj andLadder)
open CatCrypt.Quantum.Uncomputation (RevOp revGates)
open CatCrypt.Quantum.OpenQASMImport (QGate importQ)
open CatCrypt.Quantum.Qelib (qelibListMatrix Distinct)
open CatCrypt.Quantum.QrunchBasis (NoRz)
open CatCrypt.Quantum.QrunchExport
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.SwapElide (wireMatrix elideFrom elideQ relabelQ relabelQ_one)
open scoped Matrix.Norms.L2Operator

namespace CatCrypt.Quantum.QrispLang

variable {n : ℕ}

/-! ## The whole run on an export -/

/-- **The compile theorem for distinct operands.** When the prepared statements have distinct
operands, the qelib1 matrix of the input is within the bound of the run of the output matrix,
whether or not the run keeps a round. -/
theorem norm_compileQGates_sub_le_of_distinct {stage : Circuit n → Resynth n}
    (hS : StageBound stage) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    (cost : Dialect.Objective)
    (hd : ∀ g ∈ (prepQ elide snap qs).1, Distinct g) :
    ‖qelibListMatrix qs - wireMatrix (compileQGates stage k elide snap qs cost).perm *
        (Complex.exp
            (-(Complex.I * (sumPhase (compileQGates stage k elide snap qs cost).rounds).toReal)) •
          qelibListMatrix (compileQGates stage k elide snap qs cost).out)‖ ≤
      ((compileQGates stage k elide snap qs cost).snapEps +
        sumEps (compileQGates stage k elide snap qs cost).rounds : ℚ) := by
  by_cases h : (compileQGates stage k elide snap qs cost).rounds = []
  · have hr : runRounds stage k (prepQ elide snap qs).1 cost = [] := h
    have hU : wireMatrix (prepQ elide snap qs).2.1 ∈
        unitary (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
      (Optimization.RoutingPerm.qubitPermUnitary _).prop
    simp only [compileQGates, hr, finalOut, sumPhase, sumEps, List.map_nil, List.sum_nil,
      PiLin.toReal_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul,
      add_zero]
    rw [qelibListMatrix_eq_prepQ elide snap qs, ← mul_sub, CStarRing.norm_mem_unitary_mul _ hU,
      norm_sub_rev]
    exact norm_prepQ_sub_le elide snap qs hd
  · exact norm_compileQGates_sub_le hS k elide snap qs cost h

/-- Swap elision leaves a list of the basis `{rx, ry, cx, p}` relabelled by the permutation of
the scan. -/
theorem elideFrom_of_emitted (σ : Equiv.Perm (Fin n)) (l : List (QGate n))
    (hl : ∀ g ∈ l, Emitted g) : elideFrom σ l = (l.map (relabelQ σ), σ) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have hg := hl g List.mem_cons_self
    have h := ih fun x hx => hl x (List.mem_cons_of_mem g hx)
    cases g <;> simp_all [Emitted, elideFrom]

/-- Swap elision is the identity on a list of the basis `{rx, ry, cx, p}`. -/
theorem elideQ_of_emitted (l : List (QGate n)) (hl : ∀ g ∈ l, Emitted g) :
    elideQ l = (l, 1) := by
  have h : relabelQ (1 : Equiv.Perm (Fin n)) = id := funext relabelQ_one
  rw [elideQ, elideFrom_of_emitted 1 l hl, h, List.map_id]

/-- The prepared statements of a list of the basis `{rx, ry, cx, p}` have distinct operands. -/
theorem distinct_prepQ_of_emitted (elide snap : Bool) (qs : List (QGate n))
    (hq : ∀ g ∈ qs, Emitted g) : ∀ g ∈ (prepQ elide snap qs).1, Distinct g := by
  have he : (if elide then elideQ qs else (qs, 1)) = (qs, 1) := by
    rw [elideQ_of_emitted qs hq, ite_self]
  have hd : ∀ g ∈ qs, Distinct g := fun g hg => distinct_of_emitted g (hq g hg)
  cases snap with
  | false => simpa [prepQ, he] using hd
  | true =>
    simp only [prepQ, he, ↓reduceIte, AngleSnap.snapQ_fst, List.mem_map]
    rintro _ ⟨g, hg, rfl⟩
    exact (AngleSnap.distinct_snapGate g).2 (hd g hg)

/-- The clean projector of a pool has norm at most `1`. -/
theorem norm_cleanProj_le_one (anc : List (Fin n)) : ‖cleanProj anc‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨(isPred_cleanProj anc).1.2, (isPred_cleanProj anc).2⟩

/-- **Compiling a well-typed program.** For a well-typed program whose elaboration has no
real-angle `Rz`, the exported OpenQASM text reads back as statements `qs`, and on the clean pool
the output matrix of the whole run on `qs`, with its output wire permutation, the phase of the
rounds and the phase of the export, is within the snap bound plus the sum of the bounds of the
rounds of the denotation, in the `ℓ²` operator norm. -/
theorem norm_compile_export_sub_den_le {stage : Circuit n → Resynth n} (hS : StageBound stage)
    (k : ℕ) (elide snap : Bool) (cost : Dialect.Objective) {anc : List (Fin n)} {p : QProg n}
    (h : WellTyped anc p) (hr : ∀ g ∈ elabGates p anc, NoRz g) :
    ∃ qs, importQ n (exportQASM (elabGates p anc)) = some qs ∧
      let r := compileQGates stage k elide snap qs cost
      ‖Complex.exp (-(Complex.I * (exportPhase (elabGates p anc)).toReal)) •
            (wireMatrix r.perm *
              (Complex.exp (-(Complex.I * (sumPhase r.rounds).toReal)) • qelibListMatrix r.out)) *
          cleanProj anc - den p * cleanProj anc‖ ≤ ((r.snapEps + sumEps r.rounds : ℚ) : ℝ) := by
  refine ⟨_, importQ_exportQASM _, ?_⟩
  intro r
  have hc := norm_compileQGates_sub_le_of_distinct hS k elide snap (exportQ (elabGates p anc)) cost
    (distinct_prepQ_of_emitted elide snap _ (emitted_toQelib _))
  change ‖qelibListMatrix (exportQ (elabGates p anc)) - wireMatrix r.perm *
      (Complex.exp (-(Complex.I * (sumPhase r.rounds).toReal)) • qelibListMatrix r.out)‖ ≤
    ((r.snapEps + sumEps r.rounds : ℚ) : ℝ) at hc
  rw [qelibListMatrix_exportQ _ hr] at hc
  rw [← (elab_sound p anc h).1]
  set M := wireMatrix r.perm *
    (Complex.exp (-(Complex.I * (sumPhase r.rounds).toReal)) • qelibListMatrix r.out)
  set L := listMatrix (elabGates p anc)
  set x := (exportPhase (elabGates p anc)).toReal
  have hx : Complex.exp (-(Complex.I * x)) * Complex.exp (Complex.I * x) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hn : ‖Complex.exp (-(Complex.I * x))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have he : Complex.exp (-(Complex.I * x)) • M * cleanProj anc - L * cleanProj anc =
      Complex.exp (-(Complex.I * x)) • ((M - Complex.exp (Complex.I * x) • L) * cleanProj anc) := by
    rw [sub_mul, smul_sub, Matrix.smul_mul, Matrix.smul_mul, smul_smul, hx, one_smul]
  rw [he, norm_smul, hn, one_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_sub_rev] at hc
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cleanProj_le_one anc)).trans hc

/-! ## Programs without the real-angle `Rz` -/

/-- An atom is not the real-angle `Rz`. -/
def atomNoRz : RevOp n → Bool
  | .gate g => decide (NoRz g)
  | _ => true

/-- No gate leaf of the program, and no gate atom, is the real-angle `Rz`. -/
def progNoRz : QProg n → Bool
  | .skip => true
  | .gate g => decide (NoRz g)
  | .atom o => atomNoRz o
  | .seq p q | .conjugate p q => progNoRz p && progNoRz q
  | .control _ p | .withEq _ _ p | .invert p => progNoRz p
  | .compute _ _ c u => c.all atomNoRz && progNoRz u

/-- The gates of an atom without the real-angle `Rz` have exact angles. -/
theorem noRz_atomGates {o : RevOp n} (h : atomNoRz o = true) : ∀ g ∈ o.gates, NoRz g := by
  cases o with
  | gate g => simpa [RevOp.gates, atomNoRz] using h
  | mcx cs t => exact QPL.noRz_mctrlGates (g := Gate.X t) trivial cs
  | rtof c₁ c₂ t => exact QPL.noRz_rtofGates c₁ c₂ t

/-- The inverse of such an atom consists of such atoms. -/
theorem atomNoRz_inv {o : RevOp n} (h : atomNoRz o = true) : ∀ o' ∈ o.inv, atomNoRz o' = true := by
  cases o with
  | gate g =>
    simp only [atomNoRz, decide_eq_true_eq] at h
    simpa [RevOp.inv, atomNoRz] using QPL.noRz_invGate h
  | mcx cs t => simp [RevOp.inv, atomNoRz]
  | rtof c₁ c₂ t =>
    simp only [RevOp.inv, List.mem_map]
    rintro _ ⟨g, hg, rfl⟩
    simpa [atomNoRz] using QPL.noRz_invGates (QPL.noRz_rtofGates c₁ c₂ t) g hg

/-- The gates of a list of such atoms have exact angles. -/
theorem noRz_revGates {c : List (RevOp n)} (h : ∀ o ∈ c, atomNoRz o = true) :
    ∀ g ∈ revGates c, NoRz g := by
  intro g hg
  obtain ⟨o, ho, hg⟩ := List.mem_flatMap.mp hg
  exact noRz_atomGates (h o ho) g hg

/-- **Exact angles from the program.** The elaboration of a program satisfying `progNoRz` has no
real-angle `Rz`, for every pool. -/
theorem noRz_elabGates (p : QProg n) (h : progNoRz p = true) (anc : List (Fin n)) :
    ∀ g ∈ elabGates p anc, NoRz g := by
  induction p generalizing anc with
  | skip => simp [elabGates]
  | gate g => simpa [elabGates, progNoRz] using h
  | atom o => exact noRz_atomGates h
  | seq p q ihp ihq =>
    simp only [progNoRz, Bool.and_eq_true] at h
    simp only [elabGates, List.mem_append]
    exact fun g hg => hg.elim (ihp h.1 anc g) (ihq h.2 anc g)
  | control r p ih =>
    cases anc with
    | nil => simp [elabGates]
    | cons a rest =>
      exact QPL.noRz_ancillaCtrlGates a
        (QPL.noRz_mctrlGates (g := Gate.X a) trivial _) (ih h rest)
  | withEq r v p ih =>
    cases anc with
    | nil => simp [elabGates]
    | cons a rest =>
      have hX : ∀ g ∈ r.xPattern v, NoRz g := by
        intro g hg
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
        trivial
      have hE : ∀ g ∈ r.eqIntoGates v a, NoRz g := by
        intro g hg
        simp only [QRegister.Reg.eqIntoGates, List.mem_append] at hg
        rcases hg with (hg | hg) | hg
        · exact hX g hg
        · exact QPL.noRz_mctrlGates (g := Gate.X a) trivial _ g hg
        · exact hX g hg
      exact QPL.noRz_ancillaCtrlGates a hE (ih h rest)
  | invert p ih => exact QPL.noRz_invGates (ih h anc)
  | conjugate u v ihu ihv =>
    simp only [progNoRz, Bool.and_eq_true] at h
    simp only [elabGates, List.mem_append]
    rintro g ((hg | hg) | hg)
    · exact ihu h.1 anc g hg
    · exact ihv h.2 anc g hg
    · exact QPL.noRz_invGates (ihu h.1 anc) g hg
  | compute a ins c u ih =>
    simp only [progNoRz, Bool.and_eq_true, List.all_eq_true] at h
    have hi : ∀ o ∈ c.reverse.flatMap RevOp.inv, atomNoRz o = true := by
      intro o ho
      obtain ⟨o', ho', ho⟩ := List.mem_flatMap.mp ho
      exact atomNoRz_inv (h.1 o' (List.mem_reverse.mp ho')) o ho
    simp only [elabGates, List.mem_append]
    rintro g ((hg | hg) | hg)
    · exact noRz_revGates h.1 g hg
    · exact ih h.2 _ g hg
    · exact noRz_revGates hi g hg

/-! ## The compile bound against a gate list -/

/-- **The compile bound against the matrix of a gate list.** For a gate list without the
    real-angle `Rz`, the exported OpenQASM text reads back as statements `qs`, and the output
    matrix of the whole run on `qs`, with its output wire permutation, the phase of the rounds
    and the phase of the export, is within the snap bound plus the sum of the bounds of the
    rounds of the matrix of the list, in the `ℓ²` operator norm. -/
theorem norm_compile_export_sub_listMatrix_le {N : ℕ} {stage : Circuit N → Resynth N}
    (hS : StageBound stage) (kk : ℕ) (elide snap : Bool) (cost : Dialect.Objective)
    (l : List (Gate N))
    (hr : ∀ g ∈ l, NoRz g) :
    ∃ qs, importQ N (exportQASM l) = some qs ∧
      let r := compileQGates stage kk elide snap qs cost
      ‖Complex.exp (-(Complex.I * (exportPhase l).toReal)) •
            (wireMatrix r.perm *
              (Complex.exp (-(Complex.I * (sumPhase r.rounds).toReal)) • qelibListMatrix r.out)) -
          listMatrix l‖ ≤ ((r.snapEps + sumEps r.rounds : ℚ) : ℝ) := by
  refine ⟨_, importQ_exportQASM l, ?_⟩
  intro r
  have hc := norm_compileQGates_sub_le_of_distinct hS kk elide snap (exportQ l) cost
    (distinct_prepQ_of_emitted elide snap _ (emitted_toQelib _))
  change ‖qelibListMatrix (exportQ l) - wireMatrix r.perm *
      (Complex.exp (-(Complex.I * (sumPhase r.rounds).toReal)) • qelibListMatrix r.out)‖ ≤
    ((r.snapEps + sumEps r.rounds : ℚ) : ℝ) at hc
  rw [qelibListMatrix_exportQ l hr] at hc
  set M := wireMatrix r.perm *
    (Complex.exp (-(Complex.I * (sumPhase r.rounds).toReal)) • qelibListMatrix r.out)
  set x := (exportPhase l).toReal
  have hx : Complex.exp (-(Complex.I * x)) * Complex.exp (Complex.I * x) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hn : ‖Complex.exp (-(Complex.I * x))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have he : Complex.exp (-(Complex.I * x)) • M - listMatrix l =
      Complex.exp (-(Complex.I * x)) • (M - Complex.exp (Complex.I * x) • listMatrix l) := by
    rw [smul_sub, smul_smul, hx, one_smul]
  rw [he, norm_smul, hn, one_mul, norm_sub_rev]
  exact hc

/-- The theorem applies to `exControl` at the resynthesis level. -/
example := norm_compile_export_sub_den_le (stageBound_resynth (n := 3)) 2 true true .cx
  (anc := [2]) (p := exControl) (by decide) (noRz_elabGates _ (by decide) _)

end CatCrypt.Quantum.QrispLang
