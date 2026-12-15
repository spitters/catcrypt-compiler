/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumPathWP
public import CatCrypt.Quantum.QPLLoop

/-!
# The path-wise weakest precondition of QPL with while loops

The language `QPLW n α` extends QPL by sequential composition `seq` and the loop
`whileMeas i body`. A path of `whileMeas i body` passes the guard `k` times with outcome
`true`, each pass followed by a path of `body`, and leaves at a final pass with outcome
`false`; the path relation `pathOutsW` is the least relation closed under the exit and
iteration clauses. Every path is finite, so the weakest precondition `qwpW = qwpOf
pathOutsW` constrains the terminating runs only and is a partial-correctness reading.

The loop rule with an invariant `I : UPred (PCam n)` is proved by induction on the path
derivation. Adequacy sums the path outputs into the denotation: the loop is the limit of
its bounded unfoldings (`tendsto_unfold_branch`), so adequacy holds at postconditions
closed under zero and addition and topologically closed, which the support assertions of
projectors are.

## Main definitions

* `QReg.QPLW.bind` — substitution at the leaves; `whileMeas i b` is followed by
  `seq (whileMeas i b) (f ())`.
* `QReg.instMonadQPLW` — the monad structure of `QPLW n`.
* `QReg.pathOutsW p ρ a σ` — the path relation of a `QPLW` program.
* `QReg.qwpW p Q` — the path-wise weakest precondition `qwpOf (pathOutsW p) Q`.
* `QReg.instWPMonadBIQPLW`, `QReg.instWPFrameBIQPLW` — the `WPMonadBI` and `WPFrameBI`
  instances at `(QPLW n, UPred (PCam n))`.
* `QReg.measBit i` — the measurement of qubit `i` returning its outcome.
* `QReg.ownSupp P` — the support assertion of an effect `P` on the full register.

## Main results

* `QReg.pathOutsW_toQPLW` — on embedded QPL programs the paths are those of `pathOuts`.
* `QReg.qwpW_whileMeas` — the loop rule with an invariant `I`.
* `QReg.denote_branch_of_pathsW` — the branches of the denotation satisfy every family
  of predicates closed under zero, addition and limits that all path outputs satisfy.
* `QReg.sepTriple_denote_of_pathTripleW` — adequacy into `sepTriple`.
* `QReg.qPartial_denote_of_qslTripleW` — on the full register, the triple with support
  assertions of projectors gives `qPartial P (denote p) Q`.
* `QReg.qPartial_whileMeas_of_qwpW` — the loop rule with adequacy gives the conclusion of
  `whileMeas_partial_qPartial` at projector invariants.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IrisBridge.QReg

open Iris Iris.BI Iris.CMRA
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.SepTriple CatCrypt.Quantum.Loop
open CatCrypt.Quantum.QPLLoop (QPLW)
open Matrix Filter Topology
open scoped ComplexOrder

variable {n : ℕ}

/-! ## The monad of `QPLW` -/

/-- Substitution at the leaves of a `QPLW` program; a loop is followed by the
continuation at its unit outcome. -/
def QPLW.bind : {α β : Type} → QPLW n α → (α → QPLW n β) → QPLW n β
  | _, _, .ret a, f => f a
  | _, _, .gate g k, f => .gate g (QPLW.bind k f)
  | _, _, .meas i kt kf, f => .meas i (QPLW.bind kt f) (QPLW.bind kf f)
  | _, _, .fail, _ => .fail
  | _, _, .seq p k, f => .seq p (QPLW.bind k f)
  | _, _, .whileMeas i b, f => .seq (.whileMeas i b) (f ())

/-- `QPLW n` is a monad: `pure` is `ret` and `bind` substitutes at the leaves. -/
instance instMonadQPLW : Monad (QPLW n) where
  pure := QPLW.ret
  bind := QPLW.bind

/-! ## Paths -/

/-- `pathOutsW p ρ a σ`: some path of `p` started in `ρ` ends with outcome `a` in the
unnormalised state `σ`. A path of `whileMeas i b` passes the guard with outcome `true`
finitely often, each time followed by a path of `b`, and exits with outcome `false`. -/
inductive pathOutsW : {α : Type} → QPLW n α → FMat n → α → FMat n → Prop
  | ret {α : Type} (a : α) (ρ : FMat n) : pathOutsW (.ret a) ρ a ρ
  | gate {α : Type} {g : QCircuit.Gate n} {k : QPLW n α} {ρ : FMat n} {a : α} {σ : FMat n} :
      pathOutsW k ((GateUnitarity.denoteGateU g).branch () ρ) a σ →
        pathOutsW (.gate g k) ρ a σ
  | measT {α : Type} {i : Fin n} {kt kf : QPLW n α} {ρ : FMat n} {a : α} {σ : FMat n} :
      pathOutsW kt ((QPL.measQubit i).branch true ρ) a σ → pathOutsW (.meas i kt kf) ρ a σ
  | measF {α : Type} {i : Fin n} {kt kf : QPLW n α} {ρ : FMat n} {a : α} {σ : FMat n} :
      pathOutsW kf ((QPL.measQubit i).branch false ρ) a σ → pathOutsW (.meas i kt kf) ρ a σ
  | seq {α : Type} {p : QPLW n Unit} {k : QPLW n α} {ρ τ : FMat n} {a : α} {σ : FMat n} :
      pathOutsW p ρ () τ → pathOutsW k τ a σ → pathOutsW (.seq p k) ρ a σ
  | exit {i : Fin n} {b : QPLW n Unit} {ρ : FMat n} :
      pathOutsW (.whileMeas i b) ρ () ((QPL.measQubit i).branch false ρ)
  | iter {i : Fin n} {b : QPLW n Unit} {ρ τ σ : FMat n} :
      pathOutsW b ((QPL.measQubit i).branch true ρ) () τ →
        pathOutsW (.whileMeas i b) τ () σ → pathOutsW (.whileMeas i b) ρ () σ

/-- Path outcomes of the embedding `toQPLW` of a program agree with those of the program. -/
theorem pathOutsW_toQPLW {α : Type} (p : QPL n α) (ρ : FMat n) (a : α) (σ : FMat n) :
    pathOutsW p.toQPLW ρ a σ ↔ pathOuts p ρ a σ := by
  induction p generalizing ρ with
  | custom e => exact e.elim
  | ret b =>
    constructor
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .ret _ _
  | gate g k ih =>
    constructor
    · intro h
      cases h with
      | gate h => exact (ih _).1 h
    · intro h
      exact .gate ((ih _).2 h)
  | meas i kt kf iht ihf =>
    constructor
    · intro h
      cases h with
      | measT h => exact Or.inl ((iht _).1 h)
      | measF h => exact Or.inr ((ihf _).1 h)
    · rintro (h | h)
      · exact .measT ((iht _).2 h)
      · exact .measF ((ihf _).2 h)
  | fail =>
    constructor
    · intro h
      cases h
    · intro h
      exact h.elim

/-- A path outcome of a bind splits into a path outcome of the first program and one of the
continuation. -/
theorem pathOutsW_bind {α β : Type} (p : QPLW n α) (f : α → QPLW n β) :
    ∀ (ρ : FMat n) (b : β) (σ : FMat n), pathOutsW (QPLW.bind p f) ρ b σ →
      ∃ a τ, pathOutsW p ρ a τ ∧ pathOutsW (f a) τ b σ := by
  induction p with
  | ret a => exact fun ρ b σ h => ⟨a, ρ, .ret a ρ, h⟩
  | gate g k ih =>
    intro ρ b σ h
    cases h with
    | gate h =>
      obtain ⟨a, τ, h1, h2⟩ := ih f _ b σ h
      exact ⟨a, τ, .gate h1, h2⟩
  | meas i kt kf iht ihf =>
    intro ρ b σ h
    cases h with
    | measT h =>
      obtain ⟨a, τ, h1, h2⟩ := iht f _ b σ h
      exact ⟨a, τ, .measT h1, h2⟩
    | measF h =>
      obtain ⟨a, τ, h1, h2⟩ := ihf f _ b σ h
      exact ⟨a, τ, .measF h1, h2⟩
  | fail => intro ρ b σ h; cases h
  | seq p k _ ihk =>
    intro ρ b σ h
    cases h with
    | seq h1 h2 =>
      obtain ⟨a, τ', h3, h4⟩ := ihk f _ b σ h2
      exact ⟨a, τ', .seq h1 h3, h4⟩
  | whileMeas i body _ =>
    intro ρ b σ h
    cases h with
    | seq h1 h2 => exact ⟨(), _, h1, h2⟩

/-- Paths preserve positive semidefiniteness. -/
theorem pathOutsW_posSemidef {α : Type} {p : QPLW n α} {ρ : FMat n} {a : α} {σ : FMat n}
    (h : pathOutsW p ρ a σ) : ρ.PosSemidef → σ.PosSemidef := by
  induction h with
  | ret => exact id
  | gate _ ih => exact fun hρ => ih ((GateUnitarity.denoteGateU _).branch_psd () _ hρ)
  | measT _ ih => exact fun hρ => ih ((QPL.measQubit _).branch_psd true _ hρ)
  | measF _ ih => exact fun hρ => ih ((QPL.measQubit _).branch_psd false _ hρ)
  | seq _ _ ih1 ih2 => exact fun hρ => ih2 (ih1 hρ)
  | exit => exact fun hρ => (QPL.measQubit _).branch_psd false _ hρ
  | iter _ _ ih1 ih2 => exact fun hρ => ih2 (ih1 ((QPL.measQubit _).branch_psd true _ hρ))

/-- The paths from the zero state end in the zero state. -/
theorem pathOutsW_zero {α : Type} {p : QPLW n α} {ρ : FMat n} {a : α} {σ : FMat n}
    (h : pathOutsW p ρ a σ) : ρ = 0 → σ = 0 := by
  induction h with
  | ret => exact id
  | gate _ ih => exact fun hρ => ih (by rw [hρ, map_zero])
  | measT _ ih => exact fun hρ => ih (by rw [hρ, map_zero])
  | measF _ ih => exact fun hρ => ih (by rw [hρ, map_zero])
  | seq _ _ ih1 ih2 => exact fun hρ => ih2 (ih1 hρ)
  | exit => exact fun hρ => by rw [hρ, map_zero]
  | iter _ _ ih1 ih2 => exact fun hρ => ih2 (ih1 (by rw [hρ, map_zero]))

/-- Paths are linear in the input. -/
theorem pathOutsW_smul {α : Type} (c : ℂ) {p : QPLW n α} {ρ : FMat n} {a : α} {σ : FMat n}
    (h : pathOutsW p ρ a σ) : pathOutsW p (c • ρ) a (c • σ) := by
  induction h with
  | ret => exact .ret _ _
  | gate _ ih => exact .gate (by rw [map_smul]; exact ih)
  | measT _ ih => exact .measT (by rw [map_smul]; exact ih)
  | measF _ ih => exact .measF (by rw [map_smul]; exact ih)
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | exit => rw [← map_smul]; exact .exit
  | iter _ _ ih1 ih2 => exact .iter (by rw [map_smul]; exact ih1) ih2

/-! ## The weakest precondition -/

/-- The path-wise weakest precondition of a `QPLW` program in `UPred (PCam n)`. -/
def qwpW {α : Type} (p : QPLW n α) (Q : α → UPred (PCam n)) : UPred (PCam n) :=
  qwpOf (pathOutsW p) Q

/-- The path-wise weakest precondition of `QPLW` as a `WPMonadBI` instance. -/
instance instWPMonadBIQPLW : WPMonadBI (QPLW n) (UPred (PCam n)) where
  wp p := fun Q => qwpW p Q
  wp_pure a Q := qwpOf_pure a (fun _ _ _ h => by cases h; exact ⟨rfl, rfl⟩) Q
  wp_bind m f Q := qwpOf_bind (pathOutsW_bind m f) (fun _ _ _ hρ h => pathOutsW_posSemidef h hρ)
    (fun _ _ _ h => pathOutsW_zero h rfl) (fun _ c _ _ _ h => pathOutsW_smul c h) Q
  wp_mono m _ _ h := qwpOf_mono (pathOutsW m) h

/-- The frame rule of the path-wise weakest precondition of `QPLW`. -/
instance instWPFrameBIQPLW : WPFrameBI (QPLW n) (UPred (PCam n)) where
  wp_frame c Q R := qwpOf_frame (pathOutsW c) Q R

/-- The quantum separation-logic triple of `QPLW`: `P ⊢ qwpW p Q`. -/
abbrev qslTripleW {α : Type} (P : UPred (PCam n)) (p : QPLW n α)
    (Q : α → UPred (PCam n)) : Prop :=
  TripleBI P p Q

/-! ## The loop rule -/

/-- The measurement of qubit `i`, returning its outcome. -/
def measBit (i : Fin n) : QPLW n Bool :=
  .meas i (.ret true) (.ret false)

/-- The trace of a positive semidefinite path input is nonzero when some path from it
has an output of nonzero trace. -/
theorem trace_ne_zero_of_pathOutsW {α : Type} {p : QPLW n α} {ρ : FMat n} {a : α}
    {σ : FMat n} (hρ : ρ.PosSemidef) (h : pathOutsW p ρ a σ) (hσ : σ.trace ≠ 0) :
    ρ.trace ≠ 0 := by
  intro h0
  exact hσ (by rw [pathOutsW_zero h (hρ.trace_eq_zero_iff.1 h0), Matrix.trace_zero])

/-- The guard qubit and body of a loop, and `none` at every other constructor. -/
def whileData : {α : Type} → QPLW n α → Option (Fin n × QPLW n Unit)
  | _, .whileMeas i b => some (i, b)
  | _, _ => none

/-- Induction on the paths of a loop: a predicate on input and output that holds at the
exit and is preserved by one more iteration holds along every path of the loop. -/
theorem pathOutsW_whileMeas_rec {i : Fin n} {body : QPLW n Unit}
    (motive : FMat n → FMat n → Prop)
    (hexit : ∀ ρ, motive ρ ((QPL.measQubit i).branch false ρ))
    (hiter : ∀ ρ τ σ, pathOutsW body ((QPL.measQubit i).branch true ρ) () τ →
      pathOutsW (.whileMeas i body) τ () σ → motive τ σ → motive ρ σ) :
    ∀ {α : Type} {p : QPLW n α} {ρ : FMat n} {a : α} {σ : FMat n},
      pathOutsW p ρ a σ → whileData p = some (i, body) → motive ρ σ := by
  intro α p ρ a σ h
  induction h with
  | ret => intro hp; cases hp
  | gate => intro hp; cases hp
  | measT => intro hp; cases hp
  | measF => intro hp; cases hp
  | seq => intro hp; cases hp
  | exit =>
    intro hp
    cases hp
    exact hexit _
  | iter h1 h2 _ ih2 =>
    intro hp
    cases hp
    exact hiter _ _ _ h1 h2 (ih2 rfl)

/-- The loop rule along one path, stated at an unnormalised input. -/
theorem qwpW_whileMeas_path {i : Fin n} {body : QPLW n Unit} {I : UPred (PCam n)}
    {Q : Unit → UPred (PCam n)}
    (hI : I ⊢ qwpW (measBit i) (fun b => if b then qwpW body (fun _ => I) else Q ()))
    {ρ : FMat n} {u : Unit} {σ : FMat n} (h : pathOutsW (.whileMeas i body) ρ u σ) :
    ρ.PosSemidef → ρ.trace ≠ 0 → σ.trace ≠ 0 → ∀ (k : ℕ) (x : PCam n) (hx : ✓{k} x)
      (f : PCam n), I.holds k ⟨x, hx⟩ → IsFull (x • f) (ρ.trace⁻¹ • ρ) →
      ∃ x' : PCam n, ∃ hx' : ✓{k} x', IsFull (x' • f) (σ.trace⁻¹ • σ) ∧
        (Q u).holds k ⟨x', hx'⟩ := by
  cases u
  refine pathOutsW_whileMeas_rec (fun ρ σ => ρ.PosSemidef → ρ.trace ≠ 0 → σ.trace ≠ 0 →
      ∀ (k : ℕ) (x : PCam n) (hx : ✓{k} x) (f : PCam n), I.holds k ⟨x, hx⟩ →
        IsFull (x • f) (ρ.trace⁻¹ • ρ) → ∃ x' : PCam n, ∃ hx' : ✓{k} x',
          IsFull (x' • f) (σ.trace⁻¹ • σ) ∧ (Q ()).holds k ⟨x', hx'⟩) ?_ ?_ h rfl
  · intro ρ _ hρ0 hσ0 k x hx f HI hfull
    have htr : ((QPL.measQubit i).branch false (ρ.trace⁻¹ • ρ)).trace ≠ 0 := by
      rw [map_smul, Matrix.trace_smul, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hρ0) hσ0
    obtain ⟨x', hx', hF, hQ⟩ := hI k ⟨x, hx⟩ HI f _ hfull false _ (.measF (.ret _ _)) htr
    rw [map_smul, trace_inv_smul_smul (inv_ne_zero hρ0) hσ0] at hF
    exact ⟨x', hx', hF, hQ⟩
  · intro ρ τ σ h1 h2 ih hρ hρ0 hσ0 k x hx f HI hfull
    have hτ1 := (QPL.measQubit i).branch_psd true ρ hρ
    have hτ := pathOutsW_posSemidef h1 hτ1
    have hτ0 := trace_ne_zero_of_pathOutsW hτ h2 hσ0
    have hτ10 := trace_ne_zero_of_pathOutsW hτ1 h1 hτ0
    have htr : ((QPL.measQubit i).branch true (ρ.trace⁻¹ • ρ)).trace ≠ 0 := by
      rw [map_smul, Matrix.trace_smul, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hρ0) hτ10
    obtain ⟨x₁, hx₁, hF₁, hW⟩ := hI k ⟨x, hx⟩ HI f _ hfull true _ (.measT (.ret _ _)) htr
    rw [map_smul, trace_inv_smul_smul (inv_ne_zero hρ0) hτ10] at hF₁
    have htr' : (((QPL.measQubit i).branch true ρ).trace⁻¹ • τ).trace ≠ 0 := by
      rw [Matrix.trace_smul, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hτ10) hτ0
    obtain ⟨x₂, hx₂, hF₂, HI₂⟩ := hW f _ hF₁ () _ (pathOutsW_smul _ h1) htr'
    rw [trace_inv_smul_smul (inv_ne_zero hτ10) hτ0] at hF₂
    exact ih hτ hτ0 hσ0 k x₂ hx₂ f HI₂ hF₂

/-- **Loop rule** of the path-wise weakest precondition: an invariant `I` that entails
the weakest precondition of the guard, with the body re-establishing `I` on outcome
`true` and the postcondition holding on outcome `false`, entails the weakest
precondition of the loop. -/
theorem qwpW_whileMeas {i : Fin n} {body : QPLW n Unit} {I : UPred (PCam n)}
    {Q : Unit → UPred (PCam n)}
    (hI : I ⊢ qwpW (measBit i) (fun b => if b then qwpW body (fun _ => I) else Q ())) :
    I ⊢ qwpW (.whileMeas i body) Q := by
  intro k x HI f M hfull u σ hout htr
  have hM1 := hfull.trace_eq_one
  have hfull' : IsFull (x.val • f) (M.trace⁻¹ • M) := by rwa [hM1, inv_one, one_smul]
  exact qwpW_whileMeas_path hI hout hfull.posSemidef (by rw [hM1]; exact one_ne_zero) htr
    k x.val x.property f HI hfull'

/-! ## Adequacy -/

/-- The preimage of a predicate closed under zero and addition along a linear map is
closed under zero and addition. -/
theorem SumClosed.comp_linear {d : ℕ} {B : QAssn d} (hB : SumClosed B)
    (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    SumClosed fun σ => B (L σ) where
  zero := by
    rw [map_zero]
    exact hB.zero
  add x y hx hy := by
    rw [map_add]
    exact hB.add _ _ hx hy

/-- The branches of the denotation of a `QPLW` program satisfy a family of predicates
closed under zero, addition and limits when all path outputs do. -/
theorem denote_branch_of_pathsW {α : Type} (p : QPLW n α) :
    ∀ (B : α → FMat n → Prop), (∀ a, SumClosed (B a)) → (∀ a, IsClosed {σ | B a σ}) →
      ∀ ρ : FMat n, (∀ a σ, pathOutsW p ρ a σ → B a σ) → ∀ a, B a (p.denote.branch a ρ) := by
  induction p with
  | ret b =>
    intro B hB _ ρ h a
    by_cases hab : a = b
    · subst hab
      have hd : (QPLW.ret a : QPLW n _).denote.branch a ρ = ρ := by
        simp [QPLLoop.QPLW.denote, QComp.qpure]
      rw [hd]
      exact h a ρ (.ret a ρ)
    · have hd : (QPLW.ret b : QPLW n _).denote.branch a ρ = 0 := by
        simp [QPLLoop.QPLW.denote, QComp.qpure, hab]
      rw [hd]
      exact (hB a).zero
  | gate g k ih =>
    intro B hB hBc ρ h a
    have hd : (QPLW.gate g k).denote.branch a ρ =
        k.denote.branch a ((GateUnitarity.denoteGateU g).branch () ρ) := by
      change (∑' u : Unit, _) = _
      rw [tsum_fintype, Fintype.sum_unique]
    rw [hd]
    exact ih B hB hBc _ (fun a σ hp => h a σ (.gate hp)) a
  | meas i kt kf iht ihf =>
    intro B hB hBc ρ h a
    have hd : (QPLW.meas i kt kf).denote.branch a ρ =
        kt.denote.branch a ((QPL.measQubit i).branch true ρ) +
          kf.denote.branch a ((QPL.measQubit i).branch false ρ) := by
      change (∑' b : Bool, _) = _
      rw [tsum_fintype, Fintype.sum_bool]
      rfl
    rw [hd]
    exact (hB a).add _ _ (iht B hB hBc _ (fun a σ hp => h a σ (.measT hp)) a)
      (ihf B hB hBc _ (fun a σ hp => h a σ (.measF hp)) a)
  | fail =>
    intro B hB _ ρ _ a
    have hd : (QPLW.fail : QPLW n _).denote.branch a ρ = 0 := rfl
    rw [hd]
    exact (hB a).zero
  | seq p k ihp ihk =>
    intro B hB hBc ρ h a
    have hd : (QPLW.seq p k).denote.branch a ρ = k.denote.branch a (p.denote.branch () ρ) := by
      change (∑' u : Unit, _) = _
      rw [tsum_fintype, Fintype.sum_unique]
    rw [hd]
    exact ihp (fun _ τ => B a (k.denote.branch a τ)) (fun _ => (hB a).comp_linear _)
      (fun _ => (hBc a).preimage (LinearMap.continuous_of_finiteDimensional _)) ρ
      (fun u τ hp => by
        cases u
        exact ihk B hB hBc τ (fun a' σ hk => h a' σ (.seq hp hk)) a) ()
  | whileMeas i body ih =>
    intro B hB hBc ρ h a
    cases a
    have claim : ∀ (m : ℕ) (ρ : FMat n), (∀ σ, pathOutsW (.whileMeas i body) ρ () σ → B () σ) →
        B () ((unfold (QPL.measQubit i) body.denote m).branch () ρ) := by
      intro m
      induction m with
      | zero =>
        intro ρ _
        rw [unfold_branch, Finset.sum_range_zero]
        exact (hB ()).zero
      | succ m ihm =>
        intro ρ h
        rw [unfold_succ, loopStep_branch]
        refine (hB ()).add _ _ ?_ (h _ .exit)
        exact ih (fun _ τ => B () ((unfold (QPL.measQubit i) body.denote m).branch () τ))
          (fun _ => (hB ()).comp_linear _)
          (fun _ => (hBc ()).preimage (LinearMap.continuous_of_finiteDimensional _)) _
          (fun u τ hp => by
            cases u
            exact ihm τ (fun σ hl => h σ (.iter hp hl))) ()
    exact (hBc ()).mem_of_tendsto (tendsto_unfold_branch (QPL.measQubit i) body.denote () ρ)
      (Eventually.of_forall fun m => claim m ρ (h ()))

/-- A path triple of a `QPLW` program gives the `sepTriple` of its denotation at
postconditions closed under zero, addition, nonnegative scaling and limits. -/
theorem sepTriple_denote_of_pathTripleW {α : Type} {A : FMat n → Prop} {p : QPLW n α}
    {B : α → FMat n → Prop} (hB : ∀ a, ConeClosed (B a)) (hBc : ∀ a, IsClosed {σ | B a σ})
    (h : pathTripleOf A (pathOutsW p) B) : sepTriple A p.denote B :=
  fun ρ hρ hA a => denote_branch_of_pathsW p B (fun a => (hB a).toSumClosed) hBc ρ
    (fun a σ hp => (hB a).of_normalize (pathOutsW_posSemidef hp hρ) (h ρ hρ hA a σ hp)) a

/-- The support assertion of an effect `P` on the full register: the state is fixed
by `P`. -/
def ownSupp (P : QHL.Effect (2 ^ n)) : UPred (PCam n) :=
  ownSt Finset.univ (ofFull fun M => P.val * M = M)

/-- The support predicate of a matrix is closed. -/
theorem isClosed_supp (F : FMat n) : IsClosed {σ : FMat n | F * σ = σ} :=
  isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_id

/-- **Partial correctness from the separation-logic triple of `QPLW`.** On the full
register, a triple whose pre- and postconditions are the support assertions of
projector-valued effects `P` and `Q a` gives `qPartial P (denote p) Q`. -/
theorem qPartial_denote_of_qslTripleW {α : Type} [Finite α] (P : QHL.Effect (2 ^ n))
    (hP : P.val * P.val = P.val) (Q : α → QHL.Effect (2 ^ n))
    (hQ : ∀ a, (Q a).val * (Q a).val = (Q a).val) (p : QPLW n α)
    (h : qslTripleW (ownSupp P) p (fun a => ownSupp (Q a))) :
    QHLTotal.qPartial P p.denote Q := by
  have := Fintype.ofFinite α
  refine (sepTriple_supp_iff_qPartial P hP Q hQ p.denote).1 ?_
  refine sepTriple_denote_of_pathTripleW (fun a => ?_) (fun a => isClosed_supp _) ?_
  · exact { zero := mul_zero _
            add := fun x y hx hy => by rw [mul_add, hx, hy]
            smul := fun c _ x hx => by rw [Matrix.mul_smul, hx] }
  · refine pathTripleOf_of_unitTrace (fun _ _ h => pathOutsW_zero h rfl)
      (fun c _ _ _ h => pathOutsW_smul c h) (fun M hM _ => by rw [Matrix.mul_smul, hM]) ?_
    exact pathTripleOf_of_ownSt_univ h

/-- **The loop rule with adequacy** gives the conclusion of `whileMeas_partial_qPartial`
at a projector invariant `P` and a projector postcondition `Q`. -/
theorem qPartial_whileMeas_of_qwpW (i : Fin n) (body : QPLW n Unit)
    (P Q : QHL.Effect (2 ^ n)) (hP : P.val * P.val = P.val) (hQ : Q.val * Q.val = Q.val)
    (h : ownSupp P ⊢ qwpW (measBit i)
      (fun b => if b then qwpW body (fun _ => ownSupp P) else ownSupp Q)) :
    QHLTotal.qPartial P (QPLW.whileMeas i body).denote (fun _ => Q) :=
  qPartial_denote_of_qslTripleW P hP (fun _ => Q) (fun _ => hQ) _
    (qwpW_whileMeas (I := ownSupp P) (Q := fun _ => ownSupp Q) h)

end CatCrypt.Crypto.IrisBridge.QReg
