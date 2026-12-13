/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrispLangCompile
public import CatCrypt.Quantum.QrunchRefinesUpTo
public import CatCrypt.Quantum.Optimization.PassRefinesWP
public import CatCrypt.Quantum.Optimization.QPLRefinesWP

/-!
# The Qrisp-like language to the compiled output as channel refinements

A well-typed program `p` of `QrispLang` against a clean pool `anc` elaborates to the gate list
`elabGates p anc`, which the export writes as OpenQASM 2 text, the import reads back as
statements, and the run `QrunchRound.compileQGates` compiles. This module reads each step as a
statement about channels.

* The statements read back from the export have the channel of the gate list: the phase
  `exportPhase` of the export is a scalar of modulus one and does not change a unitary channel
  (`unitaryChannel_exportQ`, the squares `exportQ_sq`, `exportQ_sq_symm` of the channel level).
* The gate list acts as the denotation `den p` on the clean pool only
  (`QrispLang.elab_sound`), so its channel and the channel of `den p` agree on the states
  supported on the clean subspace and not as channels. This is `EqOnClean`, equality of the
  action on every state `ρ` with `P ρ P = ρ` for the clean projector `P`
  (`unitaryDenote_elabGates_eqOnClean`). A vertical arrow of the channel level acts on
  observations of the whole space, so equality on a subspace is stated as a relation of its
  own, with reflexivity, symmetry and transitivity, and implied by equality of channels
  (`EqOnClean.of_eq`).
* `CleanRefinesUpTo anc ε c a` is `ChannelWRP.ChannelRefinesUpTo ε c a` restricted to the
  states supported on the clean subspace. It is implied by `ChannelRefinesUpTo`, and it
  composes with `EqOnClean` on either side.
* **The chain** (`compile_refinesUpTo_den`): the unitary channel of the output of the run
  refines the channel of the program on clean states, and conversely, up to
  `2 (ε_snap + Σ ε_round)`. The composition pastes the exact steps with
  `QrunchRefinesUpTo.unitaryChannel_compileQGates_refinesUpTo`.

## Main definitions

* `EqOnClean anc c a`: the channels `c` and `a` act equally on the clean states.
* `CleanRefinesUpTo anc ε c a`: refinement up to `ε` on the clean states.
* `progChannel h`: the unitary channel of the denotation of a well-typed program.

## Main results

* `unitaryChannel_exportQ`, `exportQ_sq`, `exportQ_sq_symm`: the channel of the exported
  statements.
* `unitaryDenote_elabGates_eqOnClean`: the channel of the elaboration is the channel of the
  program on clean states.
* `compile_refinesUpTo_den`: the compiled output refines the program up to the bound of the run.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open scoped Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.AndLadder (cleanProj)
open CatCrypt.Quantum.Qelib (qelibListMatrix)
open CatCrypt.Quantum.QrunchBasis (NoRz)
open CatCrypt.Quantum.QrunchExport
open CatCrypt.Quantum.OpenQASMImport (importQ QGate)
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.SwapElide (wireMatrix)
open CatCrypt.Quantum.UnitaryChannel (unitaryChannel)
open CatCrypt.Quantum.QrispLang (QProg WellTyped den elabGates)
open CatCrypt.Quantum.Optimization.PassRefinesWP
open CatCrypt.Refinement CatCrypt.Refinement.WRPLevelsQuantum
open CatCrypt.Refinement.ChannelWRP (PSDState channelState effectExp ChannelRefinesUpTo)

noncomputable section

namespace CatCrypt.Quantum.QrispLangRefinesWP

variable {n : ℕ}

/-! ## The exported statements -/

/-- The qelib1 matrix of the exported statements of a list without the real-angle `Rz` is
unitary. -/
theorem exportQ_mem_unitaryGroup (l : List (Gate n)) (hr : ∀ g ∈ l, NoRz g) :
    qelibListMatrix (exportQ l) ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [qelibListMatrix_exportQ l hr]
  exact QrunchRefinesUpTo.exp_smul_mem_unitaryGroup _
    (Synthesis.IntervalArith.listMatrix_mem_unitaryGroup l)

/-- **The channel of the exported statements.** The unitary channel of the qelib1 matrix of the
exported statements of a gate list is the channel of the gate list: the phase of the export is a
scalar of modulus one. -/
theorem unitaryChannel_exportQ (l : List (Gate n)) (hr : ∀ g ∈ l, NoRz g)
    (hU : qelibListMatrix (exportQ l) ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    unitaryChannel ⟨qelibListMatrix (exportQ l), hU⟩ = unitaryDenote (Circuit.ofList l) := by
  rw [QFT.unitaryDenote_ofList]
  refine UnitaryChannel.unitaryChannel_eq_of_val_eq_smul (φ := (exportPhase l).toReal) ?_
  rw [mul_comm]
  exact qelibListMatrix_exportQ l hr

/-- The square of the channel level with top the channel of the gate list, bottom the unitary
channel of the exported statements, and identity vertical arrows. -/
theorem exportQ_sq (l : List (Gate n)) (hr : ∀ g ∈ l, NoRz g)
    (hU : qelibListMatrix (exportQ l) ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (circuitH (Circuit.ofList l)) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (.mk (unitaryChannel ⟨qelibListMatrix (exportQ l), hU⟩)) :=
  (sq_id_iff _ _).2 (unitaryChannel_exportQ l hr hU).symm

/-- The square in the other direction. -/
theorem exportQ_sq_symm (l : List (Gate n)) (hr : ∀ g ∈ l, NoRz g)
    (hU : qelibListMatrix (exportQ l) ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (.mk (unitaryChannel ⟨qelibListMatrix (exportQ l), hU⟩))
      (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n))) (circuitH (Circuit.ofList l)) :=
  (sq_id_iff _ _).2 (unitaryChannel_exportQ l hr hU)

/-- **The channel of the statements read back from the export.** -/
theorem unitaryChannel_importQ_exportQASM (l : List (Gate n)) (hr : ∀ g ∈ l, NoRz g)
    (qs : List (OpenQASMImport.QGate n)) (hq : importQ n (exportQASM l) = some qs)
    (hU : qelibListMatrix qs ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    unitaryChannel ⟨qelibListMatrix qs, hU⟩ = unitaryDenote (Circuit.ofList l) := by
  have h := importQ_exportQASM l
  rw [hq] at h
  obtain rfl := Option.some.inj h
  exact unitaryChannel_exportQ l hr hU

/-! ## Equality and refinement on the clean subspace -/

/-- The channels `c` and `a` act equally on every state supported on the clean subspace of
`anc`: `P ρ P = ρ` for the clean projector `P`. -/
def EqOnClean (anc : List (Fin n)) (c a : QComp (2 ^ n) Unit) : Prop :=
  ∀ ρ : PSDState (2 ^ n), cleanProj anc * ρ.1 * cleanProj anc = ρ.1 →
    channelState c ρ = channelState a ρ

/-- Equality on the clean states is reflexive. -/
theorem EqOnClean.refl (anc : List (Fin n)) (c : QComp (2 ^ n) Unit) : EqOnClean anc c c :=
  fun _ _ => rfl

/-- Equality on the clean states is symmetric. -/
theorem EqOnClean.symm {anc : List (Fin n)} {c a : QComp (2 ^ n) Unit} (h : EqOnClean anc c a) :
    EqOnClean anc a c :=
  fun ρ hρ => (h ρ hρ).symm

/-- Equality on the clean states is transitive. -/
theorem EqOnClean.trans {anc : List (Fin n)} {c b a : QComp (2 ^ n) Unit}
    (h₁ : EqOnClean anc c b) (h₂ : EqOnClean anc b a) : EqOnClean anc c a :=
  fun ρ hρ => (h₁ ρ hρ).trans (h₂ ρ hρ)

/-- Equal channels are equal on the clean states. -/
theorem EqOnClean.of_eq {anc : List (Fin n)} {c a : QComp (2 ^ n) Unit} (h : c = a) :
    EqOnClean anc c a :=
  fun _ _ => by rw [h]

/-- Refinement of `c` by `a` up to `ε` on the clean states: for every effect `E` and every
state `ρ` of trace at most `1` supported on the clean subspace, the expectation of `E` after
`a` is at most that after `c` plus `ε`. This is `ChannelWRP.ChannelRefinesUpTo` restricted to
the clean states. -/
def CleanRefinesUpTo (anc : List (Fin n)) (ε : ENNReal) (c a : QComp (2 ^ n) Unit) : Prop :=
  ∀ E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, Quantum.IsEffect E → ∀ ρ : PSDState (2 ^ n),
    ρ.1.trace.re ≤ 1 → cleanProj anc * ρ.1 * cleanProj anc = ρ.1 →
      effectExp E (channelState a ρ) ≤ effectExp E (channelState c ρ) + ε

/-- Refinement up to `ε` on all states gives refinement up to `ε` on the clean states. -/
theorem cleanRefinesUpTo_of_channelRefinesUpTo {anc : List (Fin n)} {ε : ENNReal}
    {c a : QComp (2 ^ n) Unit} (h : ChannelRefinesUpTo ε c a) : CleanRefinesUpTo anc ε c a := by
  rw [ChannelWRP.channelRefinesUpTo_iff] at h
  exact fun E hE ρ hρ _ => h E hE ρ hρ

/-- Equality on the clean states gives refinement up to every error on the clean states. -/
theorem EqOnClean.cleanRefinesUpTo {anc : List (Fin n)} {c a : QComp (2 ^ n) Unit}
    (h : EqOnClean anc c a) (ε : ENNReal) : CleanRefinesUpTo anc ε c a := by
  intro E _ ρ _ hρ
  rw [h ρ hρ]
  exact le_self_add

/-- Refinements up to errors on the clean states compose additively. -/
theorem CleanRefinesUpTo.trans {anc : List (Fin n)} {ε₁ ε₂ : ENNReal}
    {c b a : QComp (2 ^ n) Unit} (h₂ : CleanRefinesUpTo anc ε₂ c b)
    (h₁ : CleanRefinesUpTo anc ε₁ b a) : CleanRefinesUpTo anc (ε₁ + ε₂) c a := by
  intro E hE ρ hρ hP
  have h1 := h₁ E hE ρ hρ hP
  have h2 := h₂ E hE ρ hρ hP
  calc effectExp E (channelState a ρ) ≤ effectExp E (channelState b ρ) + ε₁ := h1
    _ ≤ (effectExp E (channelState c ρ) + ε₂) + ε₁ := by gcongr
    _ = effectExp E (channelState c ρ) + (ε₁ + ε₂) := by ring

/-- Refinement on the clean states, followed by equality on the clean states. -/
theorem CleanRefinesUpTo.of_eqOnClean_right {anc : List (Fin n)} {ε : ENNReal}
    {c b a : QComp (2 ^ n) Unit} (h₂ : CleanRefinesUpTo anc ε c b) (h₁ : EqOnClean anc b a) :
    CleanRefinesUpTo anc ε c a := by
  simpa using (h₂.trans (h₁.cleanRefinesUpTo 0))

/-- Refinement on the clean states, preceded by equality on the clean states. -/
theorem CleanRefinesUpTo.of_eqOnClean_left {anc : List (Fin n)} {ε : ENNReal}
    {c b a : QComp (2 ^ n) Unit} (h₂ : EqOnClean anc c b) (h₁ : CleanRefinesUpTo anc ε b a) :
    CleanRefinesUpTo anc ε c a := by
  simpa using ((h₂.cleanRefinesUpTo 0).trans h₁)

/-! ## The elaboration on the clean subspace -/

/-- The unitary channel of the denotation of a well-typed program. -/
def progChannel {anc : List (Fin n)} {p : QProg n} (h : WellTyped anc p) : QComp (2 ^ n) Unit :=
  unitaryChannel ⟨den p, (QrispLang.elab_sound p anc h).2⟩

/-- Conjugation by two matrices that agree on the range of a projector agrees on the states
supported on it. -/
theorem conj_eq_of_mul_eq {m : Type*} [Fintype m]
    {L D P ρ : Matrix m m ℂ} (hP : Pᴴ = P) (hρ : P * ρ * P = ρ) (hLD : L * P = D * P) :
    L * ρ * Lᴴ = D * ρ * Dᴴ := by
  calc L * ρ * Lᴴ = (L * P) * ρ * (L * P)ᴴ := by
        rw [Matrix.conjTranspose_mul, hP]
        calc L * ρ * Lᴴ = L * (P * ρ * P) * Lᴴ := by rw [hρ]
          _ = _ := by simp only [Matrix.mul_assoc]
    _ = (D * P) * ρ * (D * P)ᴴ := by rw [hLD]
    _ = D * ρ * Dᴴ := by
        rw [Matrix.conjTranspose_mul, hP]
        calc _ = D * (P * ρ * P) * Dᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hρ]

/-- **The elaboration as a channel on the clean subspace.** For a well-typed program, the
channel of the gate list of the elaboration equals the channel of the denotation on every state
supported on the clean pool. -/
theorem unitaryDenote_elabGates_eqOnClean {anc : List (Fin n)} {p : QProg n}
    (h : WellTyped anc p) :
    EqOnClean anc (unitaryDenote (Circuit.ofList (elabGates p anc))) (progChannel h) := by
  intro ρ hρ
  rw [QFT.unitaryDenote_ofList]
  apply Subtype.ext
  exact conj_eq_of_mul_eq (QrispLang.isPred_cleanProj anc).2 hρ (QrispLang.elab_sound p anc h).1

/-! ## The chain from the program to the compiled output -/

/-- **From a well-typed program to the compiled output.** Let the gate list of the elaboration of
a well-typed program have no real-angle `Rz`, let `qs` be the statements read back from its
export, and let the run `compileQGates` on `qs` keep a round. The unitary channel of the output
matrix `wireMatrix π * M_out` and the channel of the denotation of the program refine each other
up to `2 (ε_snap + Σ ε_round)` on every state supported on the clean pool. -/
theorem compile_refinesUpTo_den {stage : Circuit n → Resynth n} (hS : StageBound stage) (k : ℕ)
    (elide snap : Bool) (cost : Dialect.Objective) {anc : List (Fin n)} {p : QProg n}
    (h : WellTyped anc p)
    (hr : ∀ g ∈ elabGates p anc, NoRz g) (qs : List (QGate n))
    (hq : importQ n (exportQASM (elabGates p anc)) = some qs)
    (hrounds : (compileQGates stage k elide snap qs cost).rounds ≠ []) :
    CleanRefinesUpTo anc
        (ENNReal.ofReal (2 * (((compileQGates stage k elide snap qs cost).snapEps +
          sumEps (compileQGates stage k elide snap qs cost).rounds : ℚ) : ℝ)))
        (unitaryChannel ⟨_, QrunchRefinesUpTo.wireMatrix_mul_out_mem_unitaryGroup hrounds⟩)
        (progChannel h) ∧
      CleanRefinesUpTo anc
        (ENNReal.ofReal (2 * (((compileQGates stage k elide snap qs cost).snapEps +
          sumEps (compileQGates stage k elide snap qs cost).rounds : ℚ) : ℝ)))
        (progChannel h)
        (unitaryChannel ⟨_, QrunchRefinesUpTo.wireMatrix_mul_out_mem_unitaryGroup hrounds⟩) := by
  obtain ⟨u1, u2⟩ := QrunchRefinesUpTo.unitaryChannel_compileQGates_refinesUpTo hS k elide snap
    qs cost hrounds
  have e1 := unitaryChannel_importQ_exportQASM _ hr qs hq
    (QrunchRefinesUpTo.qelibListMatrix_mem_unitaryGroup_of_rounds_ne_nil hrounds)
  have e2 := unitaryDenote_elabGates_eqOnClean h
  have e3 := (EqOnClean.of_eq (anc := anc) e1).trans e2
  exact ⟨CleanRefinesUpTo.of_eqOnClean_right (cleanRefinesUpTo_of_channelRefinesUpTo u1) e3,
    CleanRefinesUpTo.of_eqOnClean_left e3.symm (cleanRefinesUpTo_of_channelRefinesUpTo u2)⟩

end CatCrypt.Quantum.QrispLangRefinesWP
