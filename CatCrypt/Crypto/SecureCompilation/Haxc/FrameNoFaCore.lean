/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom
public import CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSideAlloc
public import CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSidePass

/-!
# No frame-array name in the post-pass body of the region route

An instruction is free of frame-array names (`FrameNoFaPrinted.NoFaI`) when no name it
mentions is a frame-array name `fa.<o>.<n>` (`faB`). The allocation of the region route without
a callee writes no such name: the allocated function `RegionPhysImgGate.regionAllocFn` of a
program without `call` that passes `regionExportableB`, at a result other than one register and
at the export names of the direct route, has only `NoFaI` instructions. The fusion post-pass
`RegionPhysImgGate.postBody` keeps them, so no 64-bit reload of the post-pass body writes a
frame-array name (`X86Backend.PhysImgSidePass.reloadDstNoFaB`).

The declarations keep the namespaces of the modules that use them (`FieldDomComplete`,
`FrameNoFaPrinted`, `FrameNoFaAlloc`, `FrameNoFaAllocSplit`).

## Main definitions

* `FrameNoFaPrinted.NoFaI` — no name of the instruction is a frame-array name.
* `FrameNoFaAlloc.OpN` — no name of the operand is a frame-array name.
* `FrameNoFaAlloc.LN` — every operand of every operation of a list is `OpN`.

## Main results

* `FrameNoFaPrinted.noFa_postBody` — the fusion post-pass keeps `NoFaI`.
* `FrameNoFaAlloc.noFa_regionAllocFn`, `FrameNoFaAlloc.noFa_regionAllocFn'` — the allocated
  function of the region route has no frame-array name.
* `FrameNoFaAllocSplit.reloadDstNoFaB_of_noFa` — no 64-bit reload of a body of `NoFaI`
  instructions writes a frame-array name.
* `FrameNoFaAlloc.reloadDstNoFaB_postBody` — no 64-bit reload of the post-pass body of the
  allocated function of the region route writes a frame-array name.
-/

@[expose] public section

set_option autoImplicit false

/-! ## 1. Names of operations and sublists -/

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)

/-- The names of an operation. -/
theorem mem_instrNames_lopn {ds ss : List LOperand} {o n : String} :
    n ∈ instrNames (.Lopn ds o ss) ↔ (∃ a ∈ ds, n ∈ JasminLsemExportRewrites.opNames a) ∨
      ∃ a ∈ ss, n ∈ JasminLsemExportRewrites.opNames a := by
  simp only [instrNames, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, hn⟩
    · exact Or.inl ⟨a, ha, hn⟩
    · exact Or.inr ⟨a, ha, hn⟩
  · rintro (⟨a, ha, hn⟩ | ⟨a, ha, hn⟩)
    · exact ⟨a, Or.inl ha, hn⟩
    · exact ⟨a, Or.inr ha, hn⟩

/-- Sublists keep a predicate of every instruction. -/
theorem forall_sublist {P : Linstr → Prop} {b b' : Lcmd} (hs : b'.Sublist b)
    (h : ∀ j ∈ b, P j) : ∀ j ∈ b', P j :=
  fun j hj => h j (hs.subset hj)

/-- A predicate kept by every step of a fold over a list holds at its end. -/
theorem foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) :
    ∀ (l : List α) (x : β), P x → (∀ y a, a ∈ l → P y → P (f y a)) → P (l.foldl f x)
  | [], _, hx, _ => hx
  | a :: l, x, hx, h => foldl_inv f P l (f x a) (h x a List.mem_cons_self hx)
      (fun y a' ha hy => h y a' (List.mem_cons_of_mem _ ha) hy)

/-- The entries of a split of the pending list are entries of the list. -/
theorem mem_of_span {pend before after : List (String × String)} {f : String × String → Bool}
    {q : String × String} (hs : pend.span f = (before, q :: after)) :
    q ∈ pend ∧ ∀ p ∈ before ++ after, p ∈ pend := by
  rw [List.span_eq_takeWhile_dropWhile, Prod.mk.injEq] at hs
  have he := List.takeWhile_append_dropWhile (p := f) (l := pend)
  rw [hs.1, hs.2] at he
  refine ⟨by rw [← he]; simp, fun p hp => ?_⟩
  rw [← he]
  simp only [List.mem_append, List.mem_cons] at hp ⊢
  tauto

section Chain

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate (postBody printedBody)

/-- The dead-write elimination keeps a sublist of the body. -/
theorem deadWriteRet_sublist (b : Lcmd) : (deadWriteRet b).Sublist b := by
  unfold deadWriteRet
  split
  · next r hr =>
    split
    · conv_rhs => rw [← List.dropLast_append_getLast? r hr]
      exact (X86Backend.OwnedLprogTV.dropDeadWriteBody_sublist _).append (List.Sublist.refl _)
    · exact List.Sublist.refl _
  · exact List.Sublist.refl _

end Chain

/-- The operands of an operation; none for any other instruction. -/
def opsOf : LinstrR → List LOperand
  | .Lopn ds _ ss => ds ++ ss
  | _ => []

/-- The unfolding equation of `opsOf` at an operation. -/
@[simp] theorem opsOf_lopn {ds ss : List LOperand} {o : String} :
    opsOf (.Lopn ds o ss) = ds ++ ss := rfl

end CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete

/-! ## 2. Instructions without a frame-array name and the fusion post-pass -/

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete (mem_instrNames_lopn
  forall_sublist mem_of_span foldl_inv deadWriteRet_sublist)

/-- **An instruction without a frame-array name**: no name it mentions is a frame-array name
    `fa.<o>.<n>`. -/
def NoFaI (j : Linstr) : Prop := ∀ n ∈ instrNames j.li_i, faB n = false

/-- A cell name is no frame-array name. -/
theorem faB_memName (B : String) (off : Nat) : faB (memName B off) = false :=
  X86Backend.PhysImgFold.faB_of_hasPrefix_mem (X86Backend.PhysImgFold.memName_prefix B off).1

section Fuse

open CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHi

/-- A scratch environment whose held names are no frame-array names. -/
def EnvNoFa (env : ScratchEnv) : Prop := ∀ p ∈ env, faB p.2 = false

/-- The removal of the entries of a name keeps `EnvNoFa`. -/
theorem envNoFa_kill {env : ScratchEnv} (h : EnvNoFa env) (d : String) :
    EnvNoFa (scratchKill env d) :=
  fun p hp => h p (List.mem_of_mem_filter hp)

/-- The removal of the entries of a list of names keeps `EnvNoFa`. -/
theorem envNoFa_foldl_kill (ds : List String) {env : ScratchEnv} (h : EnvNoFa env) :
    EnvNoFa (ds.foldl scratchKill env) := by
  induction ds generalizing env with
  | nil => exact h
  | cons d ds ih => exact ih (envNoFa_kill h d)

/-- A binding to a name that is no frame-array name keeps `EnvNoFa`. -/
theorem envNoFa_bind {env : ScratchEnv} (h : EnvNoFa env) {d v : String} (hv : faB v = false) :
    EnvNoFa (scratchBind env d v) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hv
  · exact h p (List.mem_of_mem_filter hp)

/-- The resolution of a name that is no frame-array name under an environment of `EnvNoFa`
    is no frame-array name. -/
theorem faB_scratchResolve {env : ScratchEnv} (h : EnvNoFa env) {r : String}
    (hr : faB r = false) : faB (scratchResolve env r) = false := by
  unfold scratchResolve
  split
  · rename_i a v hf
    exact h _ (List.mem_of_find?_eq_some hf)
  · exact hr

/-- The home of a low product at a destination that is no frame-array name, under an
    environment without frame-array names, is no frame-array name. -/
theorem faB_lowHome {env : ScratchEnv} (h : EnvNoFa env) {d s2 : String} {rest : Lcmd}
    (hd : faB d = false) : faB (lowHome env d s2 rest) = false := by
  rcases lowHome_cases env d s2 rest with hl | hl | ⟨hl, -⟩
  · rw [hl]; exact hd
  · rw [hl]; exact faB_scratchResolve h hd
  · exact X86Backend.PhysImgFuse.faB_of_hasPrefix_k hl

/-- **The scratch step at an instruction of `NoFaI` keeps `EnvNoFa`.** -/
theorem envNoFa_scratchStep {env : ScratchEnv} (h : EnvNoFa env) {i : Linstr} (hi : NoFaI i) :
    EnvNoFa (scratchStep env i) := by
  unfold scratchStep
  split
  · rename_i dsts opn srcs he
    refine foldl_inv _ EnvNoFa _ env h ?_
    intro e d _ he'
    split
    · split
      · split
        · rename_i dn sn
          split
          · refine envNoFa_bind he' (faB_scratchResolve h (hi sn ?_))
            rw [he]
            simp [instrNames, opNames]
          · exact envNoFa_kill he' _
        · exact envNoFa_kill he' _
      · exact he'
    · exact he'
  · exact h

/-- An operation whose destinations are registers and whose one source is a register, none
    of them a frame-array name, keeps `NoFaI`. -/
theorem noFa_emit {ii : Nat} {ds : List LOperand} {o y : String}
    (hds : ∀ a ∈ ds, ∃ x, a = .reg x ∧ faB x = false) (hy : faB y = false) :
    NoFaI ⟨ii, .Lopn ds o [.reg y]⟩ := by
  intro n hn
  rcases mem_instrNames_lopn.mp hn with ⟨a, ha, hn⟩ | ⟨a, ha, hn⟩
  · obtain ⟨x, rfl, hx⟩ := hds a ha
    simp only [opNames, List.mem_singleton] at hn
    subst hn
    exact hx
  · simp only [List.mem_singleton] at ha
    subst ha
    simp only [opNames, List.mem_singleton] at hn
    subst hn
    exact hy

/-- A conditional between two names that are no frame-array names is none. -/
theorem faB_ite {c : Prop} [Decidable c] {x y : String} (hx : faB x = false)
    (hy : faB y = false) : faB (if c then x else y) = false := by
  split
  · exact hx
  · exact hy

/-- The registers `RDX`, `R14`, `R15` and the reload scratches are no frame-array names. -/
theorem faB_RDX :faB "RDX" = false := by decide +kernel
theorem faB_R14 : faB "R14" = false := by decide +kernel
theorem faB_R15 : faB "R15" = false := by decide +kernel
theorem faB_reloadScratch : faB reloadScratch = false := by decide +kernel
theorem faB_reloadScratch2 : faB reloadScratch2 = false := by decide +kernel

/-- Closes a goal `faB n = false` for a name built by conditionals from such names. -/
local macro "nofa_name" : tactic =>
  `(tactic| repeat' (with_reducible first
    | exact faB_RDX
    | exact faB_R14
    | exact faB_R15
    | exact faB_reloadScratch
    | exact faB_reloadScratch2
    | apply faB_ite
    | assumption))

/-- Closes a goal `NoFaI j` for a move or `MULX` of registers without a frame-array name. -/
local macro "nofa_emit" : tactic =>
  `(tactic| (refine noFa_emit (fun a ha => ?_) ?_ <;>
    first
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
          rcases ha with rfl | rfl <;> exact ⟨_, rfl, by nofa_name⟩)
      | nofa_name))

/-- **The high-product fusion keeps `NoFaI`**: it writes the operands of the high product,
    `RDX`, the reserved scratches and the recorded homes of low products. -/
theorem noFa_fuseMulHiAux : ∀ (b : Lcmd) (env : ScratchEnv) (pend : List (String × String)),
    EnvNoFa env → (∀ p ∈ pend, faB p.1 = false) → (∀ j ∈ b, NoFaI j) →
    ∀ j ∈ fuseMulHiAux true env pend b, NoFaI j
  | [], env, pend, _, _, _ => by rw [fuseMulHiAux]; simp
  | i :: rest, env, pend, he, hp, hb => by
    have hi := hb i List.mem_cons_self
    have hrest : ∀ j ∈ rest, NoFaI j := fun j hj => hb j (List.mem_cons_of_mem _ hj)
    have he' := envNoFa_scratchStep he hi
    intro j hj
    rw [fuseMulHiAux] at hj
    split at hj
    · rename_i d opn s1 s2 heq
      have hn : ∀ n, n = d ∨ n = s1 ∨ n = s2 → faB n = false := by
        intro n hn
        refine hi n ?_
        rw [heq]
        simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      have hd := hn d (Or.inl rfl)
      have hs1 := hn s1 (Or.inr (Or.inl rfl))
      have hs2 := hn s2 (Or.inr (Or.inr rfl))
      split at hj
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · refine noFa_fuseMulHiAux rest _ _ he' ?_ hrest j hj
          intro p hp'
          rcases List.mem_cons.mp hp' with rfl | hp'
          · grind only [faB_lowHome]
          · exact hp p hp'
      · split at hj
        · dsimp only at hj
          split at hj
          · rename_i before loDst k after hspan
            obtain ⟨hq, hba⟩ := mem_of_span hspan
            have hlo : faB loDst = false := hp _ hq
            have hpend : ∀ p ∈ before ++ after, faB p.1 = false := fun p h' => hp p (hba p h')
            split at hj
            · split at hj
              · rcases List.mem_append.mp hj with hj | hj
                · unfold squareSite at hj
                  split at hj <;>
                    simp only [List.cons_append, List.nil_append, List.mem_cons,
                      List.not_mem_nil, or_false] at hj <;>
                    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> nofa_emit
                · exact noFa_fuseMulHiAux rest _ _ (envNoFa_foldl_kill _ he') hpend hrest j hj
              · rcases List.mem_cons.mp hj with rfl | hj
                · exact hi
                · exact noFa_fuseMulHiAux rest _ _ he' hp hrest j hj
            · split at hj
              · rcases List.mem_cons.mp hj with rfl | hj
                · exact hi
                · exact noFa_fuseMulHiAux rest _ _ he' hp hrest j hj
              · have hs2r : faB (if (true && s2 == "RDX") = true then reloadScratch
                    else if (LOperand.reg s2).isSpill = true then reloadScratch2 else s2)
                    = false :=
                  faB_ite faB_reloadScratch (faB_ite faB_reloadScratch2 hs2)
                simp only [List.mem_append, List.mem_cons] at hj
                rcases hj with hj | rfl | hj | rfl | (hj | hj) | hj
                · simp only [ite_true, List.mem_singleton] at hj
                  subst hj
                  nofa_emit
                · nofa_emit
                · split at hj
                  · rw [List.mem_singleton] at hj
                    subst hj
                    nofa_emit
                  · simp at hj
                · nofa_emit
                · split at hj
                  · rw [List.mem_singleton] at hj
                    subst hj
                    nofa_emit
                  · simp at hj
                · split at hj
                  · rw [List.mem_singleton] at hj
                    subst hj
                    nofa_emit
                  · simp at hj
                · exact noFa_fuseMulHiAux rest _ _ (envNoFa_foldl_kill _ he') hpend hrest j hj
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact hi
            · exact noFa_fuseMulHiAux rest _ _ he' hp hrest j hj
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact hi
          · exact noFa_fuseMulHiAux rest _ _ he' hp hrest j hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact noFa_fuseMulHiAux rest _ _ he' hp hrest j hj
  termination_by b => b.length

end Fuse

section Chain

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate (postBody)

/-- **The fusion post-pass keeps `NoFaI`.** -/
theorem noFa_postBody {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) : ∀ j ∈ postBody b0, NoFaI j :=
  forall_sublist (deadWriteRet_sublist _)
    (noFa_fuseMulHiAux b0 [] [] (by simp [EnvNoFa]) (by simp) h)

end Chain

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted

/-! ## 3. The reloads of a body without frame-array names -/

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAllocSplit

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted (NoFaI)

/-- **No 64-bit reload of a body without frame-array names writes a frame-array name**: the
    destination of a reload is a name of the instruction. -/
theorem reloadDstNoFaB_of_noFa {B : Lcmd} (h : ∀ j ∈ B, NoFaI j) :
    X86Backend.PhysImgSidePass.reloadDstNoFaB B = true := by
  rw [X86Backend.PhysImgSidePass.reloadDstNoFaB_iff]
  intro j hj d s mn hw
  obtain ⟨he, -⟩ := CatCrypt.Crypto.Optimizer.LoadCSE.asWideReload_eq hw
  exact h j hj d (by rw [he]; simp [instrNames, opNames])

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAllocSplit

/-! ## 4. The allocated function of the region route -/

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAlloc

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter (x86Abi)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted (NoFaI faB_R14 faB_R15
  faB_reloadScratch faB_reloadScratch2 faB_memName)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete (opsOf opsOf_lopn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgEmit (faB_of_head faB_mem
  faB_physRegName faB_physNameForBody abiSaveOfExt_faB mem_extraSaves)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysAbiShape (physExpand physExpand_eq
  physRmap)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSideAlloc
  (lfundefPhysAbiOfVirtCert_body)

/-! ### Operands without a frame-array name -/

/-- **An operand without a frame-array name**: no name of the operand is a frame-array
    name. -/
def OpN (o : LOperand) : Prop := ∀ n ∈ opNames o, faB n = false

@[simp] theorem opN_reg {x : String} : OpN (.reg x) ↔ faB x = false := by
  simp [OpN, opNames]

@[simp] theorem opN_imm {v : Nat} : OpN (.imm v) := by
  simp [OpN, opNames]

@[simp] theorem opN_arr {a : String} {off : Nat} : OpN (.arr a off) := by
  simp [OpN, opNames]

@[simp] theorem opN_arrIdx {b i : String} {s : Nat} :
    OpN (.arrIdx b i s) ↔ faB b = false ∧ faB i = false := by
  simp [OpN, opNames]

/-- A list of operations whose operands are `OpN`. -/
def LN (L : List LinstrR) : Prop := ∀ r ∈ L, ∀ a ∈ opsOf r, OpN a

theorem lN_nil : LN [] := by simp [LN]

theorem lN_append {L M : List LinstrR} (h1 : LN L) (h2 : LN M) : LN (L ++ M) := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h1 r hr
  · exact h2 r hr

/-- **An instruction whose operands are `OpN` has no frame-array name.** -/
theorem noFa_of_opsOf {j : Linstr} (h : ∀ a ∈ opsOf j.li_i, OpN a) : NoFaI j := by
  intro n hn
  cases hj : j.li_i with
  | Lopn ds o ss =>
    rw [hj] at hn h
    obtain ⟨a, ha, hn⟩ := List.mem_flatMap.mp hn
    exact h a (by simpa using ha) n hn
  | _ => rw [hj] at hn; simp [instrNames] at hn

/-- An instruction equal to an operation of `OpN` operands has no frame-array name. -/
theorem noFa_of_eq {j : Linstr} {w : LinstrR} (h : j.li_i = w) (hw : ∀ a ∈ opsOf w, OpN a) :
    NoFaI j :=
  noFa_of_opsOf (by rw [h]; exact hw)

/-- A frame slot of an argument is no frame-array name. -/
theorem faB_of_abiSlotOfExt {reg q : String} (h : abiSlotOfExt reg = some q) : faB q = false := by
  unfold abiSlotOfExt at h
  split at h
  · rename_i s hs
    simp only [Option.some.injEq] at h
    subst h
    exact abiSaveOfExt_faB hs
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact faB_of_head (c := 'q') (by decide +kernel) (by decide) reg

/-- Every slot of the base reload map is no frame-array name. -/
theorem faB_of_reloadMap {body1 : Lcmd} {tk : Array Nat} {pairs : List (String × String)}
    {base q : String}
    (h : ((pairs.filterMap (fun p =>
        match abiSlotOfExt p.2 with
        | some saveName => some (physNameForBody body1 tk p.1 x86Abi, saveName)
        | none => none)).find? (fun p => p.1 == base)).map Prod.snd = some q) :
    faB q = false := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p', -, hf⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some he)
  revert hf
  cases hs : abiSlotOfExt p'.2 with
  | none => intro hf; cases hf
  | some q => intro hf; cases hf; exact faB_of_abiSlotOfExt hs

/-! ### The lowerings -/

/-- Closes a goal `LN L` for a list of operations of `OpN` operands. -/
local macro "ln_close" : tactic =>
  `(tactic| (simp only [LN, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, opsOf_lopn, List.mem_append, List.cons_append, List.nil_append,
      List.append_nil, IsEmpty.forall_iff, implies_true, and_true] <;>
    simp [*, faB_reloadScratch, faB_reloadScratch2, faB_R14, faB_R15, faB_memName,
      String.append_assoc, faB_mem, LprogIsa.x86Abi_reload, LprogIsa.x86Abi_reloadSnd]))

theorem lN_legalizeBinop {dst src : LOperand} (hd : OpN dst) (hs : OpN src) (opn mov : String) :
    LN (legalizeBinop dst src opn mov) := by
  unfold legalizeBinop
  split <;> ln_close

theorem lN_legalizeMov {dst src : LOperand} (hd : OpN dst) (hs : OpN src) (mov : String) :
    LN (legalizeMov dst src mov) := by
  unfold legalizeMov
  split <;> ln_close

theorem materializeWideImm_lN {s1 : LOperand} (hs : OpN s1) (mov : String) :
    LN (materializeWideImm s1 mov).1 ∧ OpN (materializeWideImm s1 mov).2 := by
  unfold materializeWideImm
  split
  · split
    · constructor <;> ln_close
    · exact ⟨lN_nil, hs⟩
  · exact ⟨lN_nil, hs⟩

theorem lN_scratchBinop {s0 s1 : LOperand} (h0 : OpN s0) (h1 : OpN s1) (opn mov : String) :
    LN (scratchBinop s0 s1 opn mov) := by
  unfold scratchBinop
  split <;> ln_close

theorem lN_lowerTwoAddr {dst s0 s1 : LOperand} (hd : OpN dst) (h0 : OpN s0) (h1 : OpN s1)
    (opn mov : String) : LN (lowerTwoAddr dst s0 s1 opn mov) := by
  unfold lowerTwoAddr
  obtain ⟨hp, hs⟩ := materializeWideImm_lN h1 mov
  dsimp only
  split
  · exact lN_append hp (lN_legalizeBinop hd hs _ _)
  · split
    · exact lN_append (lN_append hp (lN_scratchBinop h0 hs _ _)) (by ln_close)
    · exact lN_append (lN_append (lN_legalizeMov hd h0 _) hp) (lN_legalizeBinop hd hs _ _)

theorem lN_lowerTwoAddrShiftImm {dst s0 : LOperand} (hd : OpN dst) (h0 : OpN s0) (v : Nat)
    (opn mov : String) : LN (lowerTwoAddrShiftImm dst s0 v opn mov) := by
  unfold lowerTwoAddrShiftImm
  split
  · ln_close
  · split
    · ln_close
    · exact lN_append (lN_legalizeMov hd h0 _) (by ln_close)

theorem lN_lowerNativeShiftRotate {dst s : LOperand} (hd : OpN dst) (hs : OpN s)
    (opn mov : String) : LN (lowerNativeShiftRotate dst s opn mov) := by
  unfold lowerNativeShiftRotate
  split <;> ln_close

theorem lN_legalizeOneSrc {d s : LOperand} (hd : OpN d) (hs : OpN s) (u64 : Bool)
    (opn : String) : LN (legalizeOneSrc u64 opn d s) := by
  unfold legalizeOneSrc
  split
  · exact lN_legalizeMov hd hs _
  · ln_close

theorem lN_legalizeSpillDst {dsts srcs : List LOperand} (hd : ∀ a ∈ dsts, OpN a)
    (hs : ∀ a ∈ srcs, OpN a) (opn : String) : LN (legalizeSpillDst dsts opn srcs) := by
  unfold legalizeSpillDst
  split
  · rename_i l hl
    unfold cmovSpillDst? at hl
    split at hl
    · rename_i d c t f
      split at hl
      · cases hl
        have hd' := hd d (by simp)
        have hc := hs c (by simp)
        have ht := hs t (by simp)
        have hf := hs f (by simp)
        unfold cmovSpillSeq
        refine lN_append ?_ ?_
        · split <;> ln_close
        · split <;> split <;> ln_close
      · cases hl
    · cases hl
  · split
    · rename_i l hl
      unfold setccSpill? at hl
      split at hl
      · split at hl
        · cases hl
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
            forall_eq] at hd hs
          ln_close
        · cases hl
      · cases hl
    · split
      · rename_i l hl
        unfold andnSpill? andnSpillI? at hl
        split at hl
        · split at hl
          · cases hl
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq] at hd hs
            ln_close
          · cases hl
        · cases hl
      · intro r hr a ha
        rw [List.mem_singleton] at hr
        subst hr
        rcases List.mem_append.mp ha with ha | ha
        · exact hd a ha
        · exact hs a ha

theorem legalizeSibElem_lN {o : LOperand} (h : OpN o) :
    LN (legalizeSibElem o).1 ∧ OpN (legalizeSibElem o).2 := by
  unfold legalizeSibElem
  split
  · rename_i base idx scale
    simp only [opN_arrIdx] at h
    obtain ⟨hb, hi⟩ := h
    refine ⟨lN_append ?_ ?_, ?_⟩
    · split <;> ln_close
    · split <;> ln_close
    · simp only [opN_arrIdx]
      exact ⟨by split <;> simp [*, faB_reloadScratch2],
        by split <;> simp [*, faB_reloadScratch]⟩
  · exact ⟨lN_nil, h⟩

theorem lN_legalizeMemLoad {dst src : LOperand} (hd : OpN dst) (hs : OpN src)
    (opn mov : String) : LN (legalizeMemLoad dst src opn mov) := by
  unfold legalizeMemLoad
  obtain ⟨hp, hs'⟩ := legalizeSibElem_lN hs
  dsimp only
  refine lN_append hp ?_
  split <;> ln_close

theorem lN_legalizeMemStore {dArr addr val : LOperand} (hd : OpN dArr) (ha : OpN addr)
    (hv : OpN val) (opn mov : String) : LN (legalizeMemStore dArr addr val opn mov) := by
  unfold legalizeMemStore
  obtain ⟨hp, ha'⟩ := legalizeSibElem_lN ha
  dsimp only
  split
  · rename_i b i scale he _
    rw [he] at ha'
    simp only [opN_arrIdx] at ha'
    split
    · refine lN_append hp ?_
      ln_close
    · refine lN_append hp ?_
      ln_close
  · refine lN_append hp ?_
    ln_close
  · refine lN_append hp ?_
    ln_close

theorem lN_constIdxStore {k : Option Nat} {addr val : LOperand} {l : List LinstrR}
    (ha : OpN addr) (hv : OpN val) (h : constIdxStore? k addr val = some l) : LN l := by
  unfold constIdxStore? at h
  split at h
  · rename_i b i scale
    simp only [opN_arrIdx] at ha
    obtain ⟨hb, hi⟩ := ha
    split at h
    · split at h
      · split at h
        · cases h
          refine lN_append ?_ ?_
          · split <;> ln_close
          · ln_close
        · cases h
      · cases h
    · cases h
  · cases h

theorem lN_legalizeMemStoreK {k : Option Nat} {dArr addr val : LOperand} (hd : OpN dArr)
    (ha : OpN addr) (hv : OpN val) (opn mov : String) :
    LN (legalizeMemStoreK k dArr addr val opn mov) := by
  unfold legalizeMemStoreK
  split
  · rename_i l hl
    exact lN_constIdxStore ha hv hl
  · exact lN_legalizeMemStore hd ha hv opn mov

theorem lN_ptrLoad {q : String} (hq : faB q = false) : LN [ptrLoad q] := by
  unfold ptrLoad
  split <;> ln_close

/-- The base reload of an `OpN` operand under a reload map of slots without a frame-array name
    is of `OpN` operands. -/
theorem reloadMemrefBase_lN {mbr : String → Option String}
    (hq : ∀ b q, mbr b = some q → faB q = false) {o : LOperand} (h : OpN o) :
    LN (reloadMemrefBase mbr o).1 ∧ OpN (reloadMemrefBase mbr o).2 := by
  unfold reloadMemrefBase
  split
  · rename_i b y sc
    split
    · rename_i q hb
      simp only [opN_arrIdx] at h
      exact ⟨lN_ptrLoad (hq _ _ hb), by simp [h.2, faB_reloadScratch2]⟩
    · exact ⟨lN_nil, h⟩
  · exact ⟨lN_nil, h⟩

/-- The tagged instructions of a list of `LN` operations are of `OpN` operands. -/
theorem lN_map {L : List LinstrR} (h : LN L) (ii : Nat) :
    ∀ r ∈ L.map (fun r => (⟨ii, r⟩ : Linstr)), ∀ a ∈ opsOf r.li_i, OpN a := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  exact h r' hr'

/-! ### The expansion -/

/-- **Every instruction of the expansion is of `OpN` operands**, under a renaming whose every
    image is `OpN` and a reload map of slots without a frame-array name. -/
theorem physExpand_opN {shiftImm : ShiftImmOracle} {u64 : Bool} {rk : LOperand → LOperand}
    {mbr : String → Option String} (hq : ∀ b q, mbr b = some q → faB q = false)
    (hrk : ∀ a, OpN (rk a)) (i : Linstr) :
    ∀ r ∈ physExpand shiftImm u64 rk mbr i, ∀ a ∈ opsOf r.li_i, OpN a := by
  rw [physExpand_eq]
  dsimp only
  split
  · rename_i d dt opn s0 s1 st he
    split
    · split
      · exact lN_map (lN_lowerTwoAddrShiftImm (hrk d) (hrk s0) _ _ _) _
      · exact lN_map (lN_lowerTwoAddr (hrk d) (hrk s0) (hrk s1) _ _) _
    · split
      · rename_i d'' opn' addr val he'
        split
        · obtain ⟨hp, ha⟩ := reloadMemrefBase_lN hq (hrk addr)
          intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact lN_map hp _ r hr
          · exact lN_map (lN_legalizeMemStoreK (hrk d'') ha (hrk val) _ _) _ r hr
        · refine lN_map (lN_legalizeSpillDst ?_ ?_ _) _
          · simpa using hrk d''
          · simpa using ⟨hrk addr, hrk val⟩
      · refine lN_map (lN_legalizeSpillDst ?_ ?_ _) _
        · intro a ha
          obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
          exact hrk a'
        · intro a ha
          obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
          exact hrk a'
      · rename_i hne
        exact absurd he (hne _ _ _)
  · rename_i d opn s he
    split
    · exact lN_map (lN_lowerNativeShiftRotate (hrk d) (hrk s) _ _) _
    · split
      · obtain ⟨hp, ha⟩ := reloadMemrefBase_lN hq (hrk s)
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact lN_map hp _ r hr
        · exact lN_map (lN_legalizeMemLoad (hrk d) ha _ _) _ r hr
      · exact lN_map (lN_legalizeOneSrc (hrk d) (hrk s) _ _) _
  · intro r hr a ha
    rw [List.mem_singleton] at hr
    subst hr
    simp only [opsOf_lopn, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨a', -, rfl⟩ | ⟨a', -, rfl⟩ <;> exact hrk a'
  · rename_i h1 h2 h3
    intro r hr a ha
    rw [List.mem_singleton] at hr
    subst hr
    cases hw : i.li_i with
    | Lopn ds o ss => exact absurd hw (h3 _ _ _)
    | _ => rw [hw] at ha; simp [opsOf] at ha

/-! ### The allocated body -/

/-- **The argument materialisation is of `OpN` operands**, when no argument register is a
    frame-array name. -/
theorem buildArgPtrMaterialize_opN (virt : Lfundef) (tbl : Array Nat) {abiArgs : List String}
    (habi : ∀ a ∈ abiArgs, faB a = false) :
    ∀ r ∈ buildArgPtrMaterialize virt tbl abiArgs (fun _ => none),
      ∀ a ∈ opsOf r.li_i, OpN a := by
  intro r hr
  unfold buildArgPtrMaterialize at hr
  obtain ⟨⟨reg, j⟩, hmem, hr⟩ := List.mem_flatMap.mp hr
  have hreg : reg ∈ abiArgs := by
    obtain ⟨-, -, he⟩ := List.mem_zipIdx hmem
    rw [he]
    exact List.getElem_mem _
  have hg : faB reg = false := habi reg hreg
  have hd : faB (physNameForBody virt.lfd_body tbl (argName j)) = false :=
    faB_physNameForBody _ _ _
  simp only at hr
  split at hr
  · simp at hr
  · rcases hs : abiSlotOfExt reg with _ | q
    · split_ifs at hr <;>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;>
        intro a ha <;>
        simp only [opsOf_lopn, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha <;>
        rcases ha with rfl | rfl <;> simp [hd, hg, faB_reloadScratch]
    · have hq' := faB_of_abiSlotOfExt hs
      split_ifs at hr <;>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;>
        intro a ha <;>
        simp only [opsOf_lopn, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha <;>
        rcases ha with rfl | rfl <;> simp [hd, hq', faB_reloadScratch]

/-- **The call-free physical ABI export has no frame-array name**, when no argument register
    is one. -/
theorem noFa_lfundefPhysAbiOfVirtCert
    (virt0 : Lfundef) (outArg' : String) (inArgs' accRegs : List String)
    (shiftImm : ShiftImmOracle) (abiArgs : List String) (abiTyin : List Nat)
    (posBind : Bool) (body1 : Lcmd)
    (hb1 : body1 = (if abiArgs.length ≥ 4 then
        [⟨0, .Lopn [.reg "%livepin"] "LIVEPIN"
          ((List.range abiArgs.length).map (fun j => (.reg (argName j) : LOperand)))⟩]
        else []) ++ canonicalizeMemrefThread
          (accRegs.foldl (fun b r => aliasRegBody r outArg' b) virt0.lfd_body))
    (hcf : bodyHasCall body1 = false) (habi : ∀ a ∈ abiArgs, faB a = false) :
    ∀ j ∈ (lfundefPhysAbiOfVirtCert virt0 outArg' inArgs' accRegs shiftImm abiArgs
      abiTyin x86Abi posBind).1.lfd_body, NoFaI j := by
  rw [lfundefPhysAbiOfVirtCert_body virt0 outArg' inArgs' accRegs shiftImm abiArgs abiTyin
    posBind body1 hb1 _ rfl hcf]
  have hrm : ∀ a, OpN (physRmap body1 [] a) := by
    intro a
    simp only [physRmap, hcf, Bool.false_eq_true, ite_false]
    cases a <;> simp [remapOperand, faB_physRegName]
  have hq : ∀ b q, (((argBasePairs posBind outArg' inArgs' abiArgs).filterMap (fun p =>
      match abiSlotOfExt p.2 with
      | some saveName => some (physNameForBody body1 (physTableOut body1 []) p.1, saveName)
      | none => none)).find? (fun p => p.1 == b)).map Prod.snd = some q → faB q = false :=
    fun _ _ h => faB_of_reloadMap h
  have hpro : ∀ j ∈ buildPrologue {} #[] (fun _ => none), ∀ n ∈ instrNames j.li_i,
      faB n = false := by decide +kernel
  have hepi : ∀ j ∈ calleeSaveRestoreEpilogue, ∀ n ∈ instrNames j.li_i,
      faB n = false := by decide +kernel
  intro j hj
  simp only [insertEpilogue, List.mem_append] at hj
  rcases hj with (hj | hj) | hj | (hj | hj) | hj
  · exact hpro j hj
  · obtain ⟨r, s, hs, rfl⟩ := mem_extraSaves hj
    have hr : faB r = false := by
      have hm := (X86Backend.PhysImgEmit.abiSaveOfExt_spec hs).2
      have hall : ∀ x ∈ ["RDI", "RSI", "RDX", "RCX", "R8", "R9"], faB x = false := by
        decide +kernel
      exact hall r hm
    exact noFa_of_eq rfl (by simp [hr, abiSaveOfExt_faB hs])
  · exact noFa_of_opsOf (buildArgPtrMaterialize_opN _ _ habi j hj)
  · rcases mem_reloadArrImmBody (List.dropLast_subset _ hj) with hj | ⟨i', hi', l', hl, -, hx⟩
    · obtain ⟨i, -, hj⟩ := List.mem_flatMap.mp (List.mem_of_mem_filter hj)
      exact noFa_of_opsOf (physExpand_opN hq hrm i j hj)
    · have hi'' : ∀ a ∈ opsOf i'.li_i, OpN a := by
        obtain ⟨i, -, hi'⟩ := List.mem_flatMap.mp (List.mem_of_mem_filter hi')
        exact physExpand_opN hq hrm i i' hi'
      obtain ⟨b, q, hbq, ⟨n, w, -, rfl⟩ | ⟨d, v, k, hiv, rfl⟩⟩ := reloadArrImm_eq_some hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx
        · exact noFa_of_eq hx (lN_ptrLoad (hq _ _ hbq) _ (List.mem_singleton_self _))
        · exact noFa_of_eq hx (by simp [faB_reloadScratch2])
      · have hv : faB v = false := by
          have := hi'' (.reg v) (by rw [hiv]; simp)
          simpa using this
        rcases List.mem_cons.mp hx with hx | hx
        · exact noFa_of_eq hx (lN_ptrLoad (hq _ _ hbq) _ (List.mem_singleton_self _))
        · rcases mem_storeImmVia hx with hx | hx | hx <;>
            exact noFa_of_eq hx (by simp [hv, faB_reloadScratch, faB_reloadScratch2])
  · exact hepi j hj
  · rw [List.mem_singleton.mp hj]
    intro n hn
    simp [instrNames] at hn

/-! ### The region route -/

section Route

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate (regionAllocFn postBody)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapAlign (regionAllocBody)

/-- **The allocated function of the region route has no frame-array name**: for a program
    without `call` that passes `regionExportableB`, with a result other than one register, at
    names whose argument registers are no frame-array names, no instruction of the body of
    `regionAllocFn` names a frame array. -/
theorem noFa_regionAllocFn (a : AbiNames) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) {r : Exported}
    (hr : exportR Γ.length a.fname p Γ.length 0 = some r) (hts : ∀ w, ts ≠ [.reg w])
    (fd0 : Lfundef) (habi : ∀ x ∈ a.abiArgs, faB x = false) :
    ∀ j ∈ (regionAllocFn a ts r fd0).lfd_body, NoFaI j := by
  have hB : ∀ i ∈ regionAllocBody a Γ.length ts r, RegionAllocMapDom.ShapeB i.li_i :=
    RegionAllocMapDom.shapeB_regionAllocBody _ _ ts r fun i hi =>
      (RegionAllocMapDom.exportR_mnemDom Γ.length a.fname p hp hc _ _ r hr i hi).2.2
  have hcf := RegionAllocMapDom.bodyHasCall_of_shapeB hB
  have hb1 : regionAllocBody a Γ.length ts r =
      (if a.abiArgs.length ≥ 4 then
        [⟨0, .Lopn [.reg "%livepin"] "LIVEPIN"
          ((List.range a.abiArgs.length).map (fun j => (.reg (argName j) : LOperand)))⟩]
        else []) ++ canonicalizeMemrefThread
          (([] : List String).foldl (fun b r => aliasRegBody r a.outArg b)
            (arrBasePins a (regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none
                ts r.code r.res) []
            (resAliasOf none (some a.outArg) ts r.res))
              ++ ((regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts r.code
                  r.res) []
            (resAliasOf none (some a.outArg) ts r.res)).map
                (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩]))) := by
    unfold regionAllocBody
    split
    · exact absurd rfl (hts _)
    · rfl
  unfold regionAllocFn calleeAllocCert
  exact noFa_lfundefPhysAbiOfVirtCert _ _ _ [] (fun _ => none) _ _ true _ hb1 hcf habi

/-- **An export register name is no frame-array name**: `exportReg` upper-cases every
    character, so the name does not begin with `f`. -/
theorem faB_exportReg (s : String) : faB (exportReg s) = false := by
  unfold exportReg
  cases h : (s.toList.drop 1).map Char.toUpper with
  | nil => decide +kernel
  | cons c t =>
    have hc : c ≠ 'f' := by
      have hm : c ∈ (s.toList.drop 1).map Char.toUpper := by rw [h]; simp
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hm
      intro he
      have hl := congrArg Char.isLower he
      revert hl
      unfold Char.toUpper
      split <;> simp_all [Char.isLower]
      grind
    simpa using faB_of_head (a := String.ofList (c :: t)) (c := c) (by simp) hc ""

/-- The argument registers of the export names of the direct route are no frame-array
    names. -/
theorem faB_abiArgs_nfAbiNames (fname : String) (σ : AbiLayout) :
    ∀ x ∈ (nfAbiNames fname σ).abiArgs, faB x = false := by
  intro x hx
  simp only [nfAbiNames, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact faB_exportReg _

/-- **The allocated function of the region route at the export names of the direct route has
    no frame-array name**, for a program without `call` that passes `regionExportableB`, with
    a result other than one register. -/
theorem noFa_regionAllocFn' (fname : String) (σ : AbiLayout) {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) {r : Exported}
    (hr : exportR Γ.length (nfAbiNames fname σ).fname p Γ.length 0 = some r)
    (hts : ∀ w, ts ≠ [.reg w]) (fd0 : Lfundef) :
    ∀ j ∈ (regionAllocFn (nfAbiNames fname σ) ts r fd0).lfd_body, NoFaI j :=
  noFa_regionAllocFn _ p hp hc hr hts fd0 (faB_abiArgs_nfAbiNames fname σ)

/-- **No 64-bit reload of the post-pass body of the allocated function of the region route
    writes a frame-array name**, for a program without `call` that passes `regionExportableB`,
    with a result other than one register, at the export names of the direct route. -/
theorem reloadDstNoFaB_postBody (fname : String) (σ : AbiLayout) {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) {r : Exported}
    (hr : exportR Γ.length (nfAbiNames fname σ).fname p Γ.length 0 = some r)
    (hts : ∀ w, ts ≠ [.reg w]) (fd0 : Lfundef) :
    X86Backend.PhysImgSidePass.reloadDstNoFaB
      (postBody (regionAllocFn (nfAbiNames fname σ) ts r fd0).lfd_body) = true :=
  FrameNoFaAllocSplit.reloadDstNoFaB_of_noFa
    (FrameNoFaPrinted.noFa_postBody (noFa_regionAllocFn' fname σ p hp hc hr hts fd0))

end Route

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAlloc
