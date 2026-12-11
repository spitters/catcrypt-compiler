/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RRelWRP
public import RefinementWP.Compose
public import CatCrypt.Crypto.SecureCompilation.Ascent.FeSubSourceTower

/-!
# The leg weld as a vertical pasting of refinement squares

Three levels and three `RefinementWP.Refines` squares over one `LowCT` kernel `c` with
output slot `name`. Every program returns the output word and keeps its entry state.

```
 fieldD P fa name   (String → ZMod 2^64)        srcD spec name   (String → Nat)
      |  ascent_sq : Corres SRwordNT P fa c          |  source_sq : RRefines spec c
 kernelD c name     (SEnvScalar, semScalar)  ==  kernelD c name
      |  emit_sq : rustToJasminCom_endToEnd_unconditional
 jasD F.jcom        (Unit, Com.denote)
```

The emitted Jasmin-dialect program refines the field specification by pasting the ascent
square on the emit square (`jasmin_refines_field`), and refines the source step by pasting
the source square on the emit square (`jasmin_refines_source`). `legWeld'` and
`feSub_source_to_bytes_tower'` restate `Ascent.legWeld` and `feSub_source_to_bytes_tower`
through the two pasted squares.

## Main definitions

* `relD`: the state-keeping angelic program of an input-output relation.
* `kernelD`, `fieldD`, `srcD`, `jasD`: the programs of the middle, top and bottom levels.

## Main results

* `ascent_sq`, `source_sq`, `emit_sq`: the three squares.
* `jasmin_refines_field`, `jasmin_refines_source`: the pasted squares.
* `readout_vcomp`: the forward simulation of a pasted square.
* `legWeld'`, `feSub_source_to_bytes_tower'`: the existing statements from the pasted squares.
-/

set_option autoImplicit false

@[expose] public section

open Lean.Order Std.WP RefinementWP
open CatCrypt.Crypto.Jasmin.LowCT
open CatCrypt.Crypto.SecureCompilation.CryptoSSA (CryptoTy CVar Ctx HVec)
open CatCrypt.Crypto.SecureCompilation.LowCTToCryptoSSA (VarMap)
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectScalar
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectDirect (DTransOut)
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectDirectControl
open CatCrypt.Crypto.SecureCompilation.Dialects.RustExecSemScalarBridge
open CatCrypt.Crypto.SecureCompilation.Dialects.RustExecRoundAdeq (not_isTmp_short)
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.DialectVarBridge (toVIRVar)
open CatCrypt.Crypto.SecureCompilation.VIR.DialectToJasminCom (cryptoDialectToJasminCom)
open CatCrypt.Crypto.SecureCompilation.VIR.CompilerCorrectnessExtracted
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminComCorrect (ctTransTy)
open CatCrypt.Crypto.SecureCompilation.VIR.DialectToJasminComCorrect (ctMapValD)
open CatCrypt.Crypto.Hax.RustSubsetToLowCT (RustSrc lower lowerRefines RRefines)

namespace CatCrypt.Crypto.SecureCompilation.Ascent

/-! ## Programs of the three levels -/

/-- The state-keeping angelic program of an input-output relation `T`. -/
def relD {σ α : Type} (T : σ → α → Prop) : MonoPT σ α where
  trans Q s := ∃ v, T s v ∧ Q v s
  mono _ _ h _ := fun ⟨v, hT, hQ⟩ => ⟨v, hT, h _ _ hQ⟩

/-- The transformer of `relD T` is the angelic transformer of `T` with the state kept, the
    form `refines_optD_iff` asks of a concrete program. -/
theorem wp_relD {σ α : Type} (T : σ → α → Prop) (Q : α → σ → Prop) (E : Unit) (s : σ) :
    wp (relD T) Q E s ↔ ∃ v s', (T s v ∧ s' = s) ∧ Q v s' := by
  change (∃ v, T s v ∧ Q v s) ↔ _
  grind

/-- The kernel `c` run by `semScalar` from `env` leaves the word `w` in slot `name`. -/
def kernelRel (c : LowCT) (name : String) (env : SEnvScalar) (w : BitVec 64) : Prop :=
  ∃ env', semScalar c env = some env' ∧ env' name = some ⟨.sword 64, w⟩

/-- Middle level: the kernel `c` as a program returning the word of slot `name`. -/
def kernelD (c : LowCT) (name : String) : MonoPT SEnvScalar (BitVec 64) :=
  relD (kernelRel c name)

open Classical in
/-- Top level of the ascent: the field specification `fa` under the guard `P`, read at
    `name`. -/
noncomputable def fieldD (P : (String → ZMod (2 ^ 64)) → Prop)
    (fa : (String → ZMod (2 ^ 64)) → (String → ZMod (2 ^ 64))) (name : String) :
    MonoPT (String → ZMod (2 ^ 64)) (ZMod (2 ^ 64)) :=
  optD fun a => if P a then some (fa a name, a) else none

/-- Top level of the descent: the source step `spec`, read at `name` as a word. -/
def srcD (spec : (String → Nat) → (String → Nat)) (name : String) :
    MonoPT (String → Nat) (BitVec 64) :=
  optD fun σ => some (BitVec.ofNat 64 (spec σ name), σ)

/-- The value type of a closed Jasmin-dialect program of word type. -/
abbrev JWord : Type := ⟦mapTy (.sword 64)⟧

/-- Bottom level: the emitted closed Jasmin-dialect program. -/
noncomputable def jasD (j : Com jasminDialect (mapCtx ([] : Ctx)) (mapTy (.sword 64))) :
    MonoPT Unit JWord :=
  relD fun _ v =>
    v = j.denote (ctMapValD (.nil : Ctxt.Valuation (d := catCryptDialect) ([] : Ctx)))

/-! ## Vertical sides -/

/-- The run hypotheses of `legWeld` at a source state `rs`. -/
def Runs (c : LowCT) (rs : RustState) : Prop :=
  (∃ rs', AdeqRun c rs rs') ∧ ScalarInRange rs ∧ ∃ rs₁, RustExec 0 canonicalLeafSpec c rs rs₁

/-- Side of the emit square: the kernel's entry environment reflects a source state from
    which `c` runs. -/
def entryRel (c : LowCT) (_ : Unit) (env : SEnvScalar) : Prop :=
  ∃ rs, env = derivedEnv rs ∧ Runs c rs

/-- Side of the source square: the entry environment reflects a source state with scalar
    map `σ`. -/
def srcRel (c : LowCT) (env : SEnvScalar) (σ : String → Nat) : Prop :=
  ∃ rs, env = derivedEnv rs ∧ rs.rsScalar = σ ∧ Runs c rs

/-! ## The level change `semScalar` / `RustExec` (library: `agreeRun`) -/

/-- The word `semScalar` leaves at `name` is the scalar of every `RustExec` run. -/
theorem kernel_word {c : LowCT} {name : String} (hNT : ¬ isTmpName name) {rs : RustState}
    (hR : Runs c rs) {w : BitVec 64} (hk : kernelRel c name (derivedEnv rs) w) :
    ∀ rs₁, RustExec 0 canonicalLeafSpec c rs rs₁ → w = BitVec.ofNat 64 (rs₁.rsScalar name) := by
  intro rs₁ hexec
  obtain ⟨⟨rs', hRun⟩, hIR, _⟩ := hR
  obtain ⟨env', hsem, hw⟩ := hk
  obtain ⟨rfl, envB, hSemB, hBoundB, _⟩ :=
    agreeRun hRun hexec (envBoundOn_true_of_envRel (envRel_derivedEnv rs)) hIR (readsOK_true c)
  rw [hsem] at hSemB
  obtain rfl := Option.some.inj hSemB
  rw [hBoundB name (le_afterB c _ name trivial) hNT] at hw
  have := (Option.some.injEq _ _).mp hw.symm; simpa using this

/-- The kernel runs under `semScalar` from a reflected entry environment. -/
theorem kernel_runs {c : LowCT} {name : String} (hNT : ¬ isTmpName name) {rs : RustState}
    (hR : Runs c rs) : ∃ w, kernelRel c name (derivedEnv rs) w := by
  obtain ⟨⟨rs', hRun⟩, hIR, rs₁, hexec⟩ := hR
  obtain ⟨rfl, envB, hSemB, hBoundB, _⟩ :=
    agreeRun hRun hexec (envBoundOn_true_of_envRel (envRel_derivedEnv rs)) hIR (readsOK_true c)
  exact ⟨_, envB, hSemB, hBoundB name (le_afterB c _ name trivial) hNT⟩

/-! ## The three squares -/

/-- **Ascent square.** `Corres SRwordNT P fa c` is the refinement of the field
    specification by the kernel. Library: `refines_optD_iff`. -/
theorem ascent_sq {c : LowCT} {name : String} (hNT : ¬ isTmpName name)
    {fa : (String → ZMod (2 ^ 64)) → (String → ZMod (2 ^ 64))}
    {P : (String → ZMod (2 ^ 64)) → Prop} (h : Corres SRwordNT P fa c) :
    RefinementWP.Refines top (Concretization.ofStateRel SRwordNT) (fun _ : Unit => (bot : Unit))
      (kernelD c name) (fieldD P fa name) (fun w z _ => wEnc w = z) := by
  refine (refines_optD_iff (Rv := fun z w => wEnc w = z)
    (T := fun s v s' => kernelRel c name s v ∧ s' = s) (kernelD c name)
    (fun Q s => wp_relD _ Q _ s)).2 ?_
  intro env a p hSR hf
  by_cases hP : P a
  · obtain ⟨env', hsem, hSR'⟩ := h env a hSR hP
    obtain ⟨w, hw, hwenc⟩ := hSR' name hNT
    simp only [hP, ite_true, Option.some.injEq] at hf
    subst hf
    exact ⟨w, env, ⟨⟨env', hsem, hw⟩, rfl⟩, hwenc, hSR⟩
  · simp [hP] at hf

/-- **Source square** (the bridge `RRefines → Refines`). The kernel refines the source step.
    Library: `refines_optD_iff`, `agreeRun` through `kernel_runs` and `kernel_word`. -/
theorem source_sq {c : LowCT} {name : String} (hNT : ¬ isTmpName name)
    {spec : (String → Nat) → (String → Nat)} (hRef : RRefines spec c) :
    RefinementWP.Refines top (Concretization.ofStateRel (srcRel c)) (fun _ : Unit => (bot : Unit))
      (kernelD c name) (srcD spec name) (fun w w' _ => w = w') := by
  refine (refines_optD_iff (Rv := fun w' w => w = w')
    (T := fun s v s' => kernelRel c name s v ∧ s' = s) (kernelD c name)
    (fun Q s => wp_relD _ Q _ s)).2 ?_
  rintro env σ p ⟨rs, rfl, rfl, hR⟩ hf
  obtain rfl := Option.some.inj hf
  obtain ⟨w, hk⟩ := kernel_runs hNT hR
  obtain ⟨rs₁, hexec, hσ⟩ := hRef 0 canonicalLeafSpec rs
  refine ⟨w, _, ⟨hk, rfl⟩, ?_, rs, rfl, rfl, hR⟩
  rw [kernel_word hNT hR hk rs₁ hexec, hσ]

/-- The emit leg at a word of the kernel. Library:
    `rustToJasminCom_endToEnd_unconditional`, `agreeRun` at the empty entry environment. -/
theorem emit_word {c : LowCT} {name : String} (hNT : ¬ isTmpName name)
    (hReads : readsOK (fun _ => False) c) (hOut : afterB (fun _ => False) c name)
    (F : FrontOut c name) {rs : RustState} (hR : Runs c rs) {w : BitVec 64}
    (hk : kernelRel c name (derivedEnv rs) w) :
    F.jcom.denote (ctMapValD (.nil : Ctxt.Valuation (d := catCryptDialect) ([] : Ctx)))
      = ctTransTy w := by
  obtain ⟨rs₁, hexec⟩ := hR.2.2
  obtain rfl := kernel_word hNT hR hk rs₁ hexec
  obtain ⟨⟨rs', hRun⟩, hIR, _⟩ := hR
  obtain ⟨hrs, env', hSem, hBound', _⟩ :=
    agreeRun hRun hexec (B := fun _ => False) (env := fun _ => none)
      (fun _ hx _ => hx.elim) hIR hReads
  subst hrs
  have hVal : env' name = some ⟨.sword 64, BitVec.ofNat 64 (rs₁.rsScalar name)⟩ :=
    hBound' name hOut hNT
  exact (rustToJasminCom_endToEnd_unconditional VarMap.empty c F.o 0 canonicalLeafSpec
    rs rs₁ HVec.nil (.nil : Ctxt.Valuation (d := catCryptDialect) ([] : Ctx)) (fun _ => none)
    env' name F.w _ F.com F.jcom hRun.toIsCoveredSCtl F.hTrans hexec
    (CatCrypt.Crypto.SecureCompilation.BorrowSafety.entry_interp rs) consistentS_empty hSem
    F.hName hVal F.hRet F.hCom).2

/-- **Emit square** (descent). The emitted Jasmin-dialect program refines the kernel: its
    value is the `ctTransTy` image of the kernel's output word. -/
theorem emit_sq {c : LowCT} {name : String} (hNT : ¬ isTmpName name)
    (hReads : readsOK (fun _ => False) c) (hOut : afterB (fun _ => False) c name)
    (F : FrontOut c name) :
    RefinementWP.Refines top (Concretization.ofStateRel (entryRel c)) (fun _ : Unit => (bot : Unit))
      (jasD F.jcom) (kernelD c name) (fun v w _ => v = ctTransTy (t := .sword 64) w) := by
  refine refines_top_iff.2 fun Qa Ea u => ?_
  rintro ⟨env, ⟨rs, rfl, hR⟩, w, hk, hQ⟩
  refine ⟨_, rfl, ?_⟩
  exact (Concretization.post_apply ..).2
    ⟨w, emit_word hNT hReads hOut F hR hk, _, ⟨rs, rfl, hR⟩, hQ⟩

/-! ## The pasted squares -/

/-- **The pasted theorem.** The emitted program refines the field specification: the
    vertical composite of the ascent square with the emit square. -/
theorem jasmin_refines_field {c : LowCT} {name : String} (hNT : ¬ isTmpName name)
    (hReads : readsOK (fun _ => False) c) (hOut : afterB (fun _ => False) c name)
    (F : FrontOut c name) {fa : (String → ZMod (2 ^ 64)) → (String → ZMod (2 ^ 64))}
    {P : (String → ZMod (2 ^ 64)) → Prop} (hCorres : Corres SRwordNT P fa c) :
    RefinementWP.Refines top
      ((Concretization.ofStateRel (entryRel c)).comp (Concretization.ofStateRel SRwordNT))
      (fun _ : Unit => (bot : Unit)) (jasD F.jcom) (fieldD P fa name)
      ((Concretization.ofStateRel (entryRel c)).relComp
        (fun v w _ => v = ctTransTy (t := .sword 64) w) (fun w z _ => wEnc w = z)) := by
  have hA := ascent_sq hNT hCorres
  have hD := emit_sq hNT hReads hOut F
  have h := Refines.vcomp_top (@Concretization.ofStateRel_supPreserving _ _ (entryRel c)) hA hD
  exact h

/-- The emitted program refines the source step: the vertical composite of the source
    square with the emit square. -/
theorem jasmin_refines_source {c : LowCT} {name : String} (hNT : ¬ isTmpName name)
    (hReads : readsOK (fun _ => False) c) (hOut : afterB (fun _ => False) c name)
    (F : FrontOut c name) {spec : (String → Nat) → (String → Nat)} (hRef : RRefines spec c) :
    RefinementWP.Refines top
      ((Concretization.ofStateRel (entryRel c)).comp (Concretization.ofStateRel (srcRel c)))
      (fun _ : Unit => (bot : Unit)) (jasD F.jcom) (srcD spec name)
      ((Concretization.ofStateRel (entryRel c)).relComp
        (fun v w _ => v = ctTransTy (t := .sword 64) w) (fun w w' _ => w = w')) := by
  have hS := source_sq hNT hRef
  have hD := emit_sq hNT hReads hOut F
  have h := Refines.vcomp_top (@Concretization.ofStateRel_supPreserving _ _ (entryRel c)) hS hD
  exact h

/-! ## Reading a pasted square -/

/-- The forward simulation of a square pasted from two squares along state relations, with
    an `optD` program on top and a `relD` program at the bottom. -/
theorem readout_vcomp {σ τ A α β B : Type} {R₂ : σ → τ → Prop} {R₁ : τ → A → Prop}
    {T : σ → α → Prop} {f : A → Option (B × A)} {Q₂ : α → β → Prop} {Q₁ : β → B → Prop}
    {eps : Unit → Unit}
    (h : RefinementWP.Refines top
      ((Concretization.ofStateRel R₂).comp (Concretization.ofStateRel R₁)) eps (relD T) (optD f)
      ((Concretization.ofStateRel R₂).relComp (fun v w _ => Q₂ v w) (fun w b _ => Q₁ w b)))
    (s : σ) (t : τ) (a : A) (p : B × A) (h₂ : R₂ s t) (h₁ : R₁ t a) (hf : f a = some p) :
    ∃ v, T s v ∧ ∃ w, Q₂ v w ∧ Q₁ w p.1 := by
  have h1 := refines_top_iff.1 h (fun b _ => b = p.1) () s
    ⟨t, h₂, a, h₁, by rw [wp_optD_apply, hf]⟩
  obtain ⟨v, s', ⟨hT, rfl⟩, hpost⟩ := (wp_relD T _ _ s).1 h1
  obtain ⟨b, hR, _, _, _, _, rfl⟩ := (Concretization.post_apply ..).1 hpost
  simp only [Concretization.relComp, Lean.Order.iSup_apply, iSup_prop_eq_exists, meet_apply,
    meet_prop_eq_and, Concretization.ofStateRel] at hR
  grind

/-! ## The existing statements, from the pasted squares -/

/-- The statement of `Ascent.legWeld`, read off `jasmin_refines_source` and
    `jasmin_refines_field`. -/
theorem legWeld'
    (c : LowCT) (spec : (String → Nat) → (String → Nat))
    (hRef : RRefines spec c)
    {rs : RustState} (hRun : ∃ rs', AdeqRun c rs rs') (hIR : ScalarInRange rs)
    (name : String) (hNT : ¬ isTmpName name)
    (hReads : readsOK (fun _ => False) c) (hOut : afterB (fun _ => False) c name)
    (F : FrontOut c name)
    (fa : (String → ZMod (2 ^ 64)) → (String → ZMod (2 ^ 64)))
    (P : (String → ZMod (2 ^ 64)) → Prop)
    (hCorres : Corres SRwordNT P fa c) (hP : P (derivedAbs rs)) :
    F.jcom.denote (ctMapValD (.nil : Ctxt.Valuation (d := catCryptDialect) ([] : Ctx)))
        = ctTransTy (BitVec.ofNat 64 (spec rs.rsScalar name))
      ∧ wEnc (BitVec.ofNat 64 (spec rs.rsScalar name)) = fa (derivedAbs rs) name := by
  obtain ⟨rs₁, hexec, -⟩ := hRef 0 canonicalLeafSpec rs
  have hR : Runs c rs := ⟨hRun, hIR, rs₁, hexec⟩
  have hDS := readout_vcomp (jasmin_refines_source hNT hReads hOut F hRef)
    () (derivedEnv rs) rs.rsScalar _ ⟨rs, rfl, hR⟩ ⟨rs, rfl, rfl, hR⟩ rfl
  have hDA := readout_vcomp (jasmin_refines_field hNT hReads hOut F hCorres)
    () (derivedEnv rs) (derivedAbs rs) (fa (derivedAbs rs) name, derivedAbs rs)
    ⟨rs, rfl, hR⟩ (srwordNT_derivedEnv rs) (by simp [hP])
  obtain ⟨v, rfl, w, hvw, rfl⟩ := hDS
  obtain ⟨v', hv', w', hvw', hw'⟩ := hDA
  obtain rfl : w' = BitVec.ofNat 64 (spec rs.rsScalar name) := (hv' ▸ hvw').symm.trans hvw
  exact ⟨hvw, hw'⟩

/-- The statement of `Ascent.feSub_source_to_bytes_tower`, through `legWeld'`. -/
theorem feSub_source_to_bytes_tower' :
    feJcom.denote (ctMapValD (.nil : Ctxt.Valuation (d := catCryptDialect) ([] : Ctx)))
        = ctTransTy feSubSourceWord
      ∧ wEnc feSubSourceWord
          = ((av : Nat) : ZMod (2 ^ 64)) - ((bv : Nat) : ZMod (2 ^ 64)) := by
  have h := legWeld' feSubC (RustSrc.exec feSubSrc)
    (rrefines_of_litNorm feSubC_litNorm (lowerRefines feSubSrc feSubSrc_ifFree feSubSrc_limbFree))
    ⟨frsF, feSubC_run⟩ scalarInRange_default "r0" (not_isTmp_short "r0" (by decide))
    feSubC_readsOK feSubC_out ⟨fO, fHTrans, fW, fHName, fCom, fHRet, feJcom, fHCom⟩ faSub
    (fun _ => True) feSub_corres trivial
  exact ⟨h.1, h.2.trans (faSub_at_r0 _)⟩

end CatCrypt.Crypto.SecureCompilation.Ascent
