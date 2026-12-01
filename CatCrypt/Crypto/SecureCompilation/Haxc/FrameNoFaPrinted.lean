/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomNamePass
import CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap

/-!
# No frame-array name in the printed body

An instruction is free of frame-array names (`NoFaI`) when no name it mentions is a
frame-array name `fa.<o>.<n>` (`faB`). The passes from the allocated body to the printed body
(`RegionPhysImgGate.printedBody`) keep such instructions: every name a pass writes is a name
of its input, a general-purpose register, a reserved scratch register or its save slot, a cell
name `mem.<B>.<off>`, or a holder the pass recorded from an earlier instruction, and none of
these is a frame-array name. The proofs follow those of `FieldDomComplete.namesOK_printed` at
the predicate `faB n = false`.

A printed body without a frame-array name has no frame array (`FrameSlotMap.faSlotsOf`), so
the slot map `FrameSlotMap.slotArrR` of the region route with frame arrays is `slotArrOf` and
the entry bases `FrameSlotMap.baseRF` are `ImageAddrRouteW.baseR`.

## Main definitions

* `NoFaI` — no name of the instruction is a frame-array name.

## Main results

* `noFa_postBody`, `noFa_optimizeBasicBlocks`, `noFa_foldIndexedBody`, `noFa_reallocBody`,
  `noFa_twoAddrBody`, `noFa_cmpReload` — the passes keep `NoFaI`.
* `noFa_printedBody`, `noFa_frameTrim_printedBody` — the printed body of an allocated body of
  `NoFaI` instructions is of `NoFaI` instructions.
* `faSlotsOf_printedBody`, `slotArrR_printedBody`, `baseRF_printedBody` and their trimmed
  forms — the slot map and the entry bases with frame arrays at such a printed body.
* `slotArrR_printed` — at the first printed body of the region route without a callee.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (bodyNamesI)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete (mem_instrNames_lopn
  forall_sublist names_legalizeInstr spillCmp?_eq names_of_subset mem_of_span foldl_inv
  deadWriteRet_sublist frameTrim_sublist mem_instrNames_toL)

/-! ## 1. Instructions without a frame-array name -/

/-- **An instruction without a frame-array name**: no name it mentions is a frame-array name
    `fa.<o>.<n>`. -/
def NoFaI (j : Linstr) : Prop := ∀ n ∈ instrNames j.li_i, faB n = false

/-- A general-purpose register is no frame-array name. -/
theorem faB_of_isPhysGP {s : String} (h : X86Backend.LcmdCopyPropagate.isPhysGP s = true) :
    faB s = false :=
  X86Backend.PhysImgFold.faB_of_gpNameB (by rwa [X86Backend.PhysImgFold.isPhysGP_eq_gpNameB] at h)

/-- A cell name is no frame-array name. -/
theorem faB_memName (B : String) (off : Nat) : faB (memName B off) = false :=
  X86Backend.PhysImgFold.faB_of_hasPrefix_mem (X86Backend.PhysImgFold.memName_prefix B off).1

/-! ## 2. The load CSE and the optimiser -/

section Opt

open CatCrypt.Crypto.Optimizer.LoadCSE
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSidePass (OpRw RwClosed
  forall_preLoad forall_optimizeBasicBlocks)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogOptPipeline (optimizeBasicBlocks)

/-- The environment of the load CSE after an instruction without a frame-array name keeps
    holders without a frame-array name. -/
theorem stepLoad_env_noFa (h : LoadEnv) (i : Linstr) (hh : ∀ p ∈ h, faB p.2 = false)
    (hi : NoFaI i) : ∀ p ∈ (stepLoad h i).2, faB p.2 = false := by
  cases hr : asWideReload i.li_i with
  | none =>
    rw [stepLoad_env_of_not_wideReload h i hr]
    intro p hp
    exact hh p (mem_foldl_killReg _ _ _ (mem_foldl_killSlot _ _ _ hp).1).1
  | some dsm =>
    obtain ⟨d, s, mn⟩ := dsm
    rw [stepLoad_env_of_wideReload h i hr]
    intro p hp
    rcases CatCrypt.Crypto.SecureCompilation.VIR.LprogStoreToLoad.mem_set hp with
      ⟨hmem, _⟩ | rfl
    · exact hh p (mem_killReg (mem_killSlot hmem).1).1
    · obtain ⟨he, -⟩ := asWideReload_eq hr
      exact hi d (by rw [he]; simp [instrNames, opNames])

/-- The instruction of the load CSE at an instruction without a frame-array name, under
    holders without one, has none. -/
theorem stepLoad_noFa (h : LoadEnv) (i : Linstr) (hh : ∀ p ∈ h, faB p.2 = false)
    (hi : NoFaI i) : NoFaI (stepLoad h i).1 := by
  rcases stepLoad_cases h i with he | ⟨d, s, r, mn, ha, hf, -, he⟩
  · rw [he]; exact hi
  · rw [he]
    obtain ⟨hw, -⟩ := asWideReload_eq ha
    have hr : faB r = false := hh (s, r)
      (CatCrypt.Crypto.SecureCompilation.VIR.LprogStoreToLoad.mem_of_find hf)
    intro n hn
    simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact hi n (by rw [hw]; simp [instrNames, opNames])
    · exact hr

/-- **The load CSE keeps `NoFaI`**, from an environment of holders without a frame-array
    name. -/
theorem noFa_loadCSEAux : ∀ (b : Lcmd) (h : LoadEnv), (∀ p ∈ h, faB p.2 = false) →
    (∀ j ∈ b, NoFaI j) → ∀ j ∈ loadCSEAux h b, NoFaI j
  | [], _, _, _ => by simp
  | i :: is, h, hh, hb => by
    rw [loadCSEAux_cons]
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact stepLoad_noFa h i hh (hb i List.mem_cons_self)
    · exact noFa_loadCSEAux is _
        (stepLoad_env_noFa h i hh (hb i List.mem_cons_self))
        (fun j hj => hb j (List.mem_cons_of_mem _ hj)) j hj

/-- **The load CSE keeps `NoFaI`.** -/
theorem noFa_loadCSE {b : Lcmd} (hb : ∀ j ∈ b, NoFaI j) : ∀ j ∈ loadCSE b, NoFaI j := by
  rw [loadCSE_eq]
  exact noFa_loadCSEAux b [] (by simp) hb

/-- **`NoFaI` is closed under the source rewrites of the copy propagation**: a rewritten
    source is a general-purpose register or an immediate. -/
theorem noFa_rwClosed : RwClosed NoFaI := by
  intro i dsts opn srcs g hi he hg n hn
  rcases mem_instrNames_lopn.mp hn with ⟨a, ha, hn⟩ | ⟨a', ha', hn⟩
  · exact hi n (by rw [he]; exact mem_instrNames_lopn.mpr (Or.inl ⟨a, ha, hn⟩))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rcases hg a with h | ⟨u, -, hf, -⟩
    · rw [h] at hn
      exact hi n (by rw [he]; exact mem_instrNames_lopn.mpr (Or.inr ⟨a, ha, hn⟩))
    · cases hga : g a with
      | reg s =>
        rw [hga] at hf hn
        simp only [opNames, List.mem_singleton] at hn
        subst hn
        exact faB_of_isPhysGP hf
      | imm _ => rw [hga] at hn; simp [opNames] at hn
      | arr _ _ => rw [hga] at hf; cases hf
      | arrIdx _ _ _ => rw [hga] at hf; cases hf

/-- **The basic-block optimiser keeps `NoFaI`.** -/
theorem noFa_optimizeBasicBlocks {b : Lcmd} (h : ∀ j ∈ b, NoFaI j) :
    ∀ j ∈ optimizeBasicBlocks b, NoFaI j :=
  forall_optimizeBasicBlocks h fun _ _ _ hs => noFa_loadCSE (forall_preLoad noFa_rwClosed hs)

end Opt

/-! ## 3. The constant-index fold -/

section Fold

open CatCrypt.Crypto.SecureCompilation.X86Backend.ConstIndexFold (constIndexFoldBody
  foldIndexedBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgFold (foldCore_getElem? foldInstr_cases
  spellMemInstr_cases)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSidePass (forall_dropDeadImmBody)

/-- **The constant-index fold keeps `NoFaI`**: a folded load or store has names of its
    access. -/
theorem noFa_constIndexFoldBody {b : Lcmd} (h : ∀ j ∈ b, NoFaI j) :
    ∀ j ∈ constIndexFoldBody b, NoFaI j := by
  intro j hj
  unfold constIndexFoldBody at hj
  dsimp only at hj
  split at hj
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    obtain ⟨i, e, h1, h2, -⟩ := foldCore_getElem? _ _ b [] k _ (List.getElem?_eq_getElem hk)
    have hi := h i (List.mem_of_getElem? h1)
    rw [h2]
    rcases foldInstr_cases _ e i.li_i with hf | ⟨d, B, x, sc, off, he, hf⟩ |
        ⟨d, B, x, sc, vn, off, he, hf⟩ | ⟨d, x, n, he, hf, -⟩
    · rw [hf]
      exact hi
    · rw [hf]
      intro n hn
      refine hi n ?_
      simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
      subst hn
      rw [he]
      simp [instrNames, opNames]
    · rw [hf]
      intro n hn
      refine hi n ?_
      simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
      rw [he]
      simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · rw [hf]
      intro n' hn
      refine hi n' ?_
      simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
      subst hn
      rw [he]
      simp [instrNames, opNames]
  · exact h j hj

/-- **The fold, the dead-move elimination and the spelling keep `NoFaI`**: the spelling
    names the cell `memName B off` of a displacement source. -/
theorem noFa_foldIndexedBody {b : Lcmd} (h : ∀ j ∈ b, NoFaI j) :
    ∀ j ∈ foldIndexedBody b, NoFaI j := by
  have h1 := forall_dropDeadImmBody (noFa_constIndexFoldBody h)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  have hi' := h1 i hi
  rcases spellMemInstr_cases i.li_i with he | ⟨d, B, off, he, o, hs, -⟩ |
      ⟨d, B, off, vn, he, o, hs, -⟩
  · intro n hn
    exact hi' n (by rw [he] at hn; exact hn)
  · intro n hn
    dsimp only at hn
    rw [hs] at hn
    simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact hi' n (by rw [he]; simp [instrNames, opNames])
    · exact faB_memName B off
  · intro n hn
    dsimp only at hn
    rw [hs] at hn
    simp only [instrNames, opNames, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact faB_memName B off
    · exact hi' n (by rw [he]; simp [instrNames, opNames])

end Fold

/-! ## 4. The register re-allocation -/

section Realloc

open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (IsaAbi)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogGpRealloc
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogGpReallocCfg (annotate_fst)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogGpReallocLeak (Piece.toLcmd pieces_flatten)

/-- A map of locations whose values are no frame-array names. -/
def CurNoFa (m : Cur) : Prop := ∀ k v : String, (m[k]? : Option String) = some v → faB v = false

/-- The empty map of locations is `CurNoFa`. -/
theorem curNoFa_empty :CurNoFa ({} : Cur) := by
  intro k v h
  simp at h

/-- An insertion of a name that is no frame-array name keeps `CurNoFa`. -/
theorem curNoFa_insert {m : Cur} (hm : CurNoFa m) {k c : String} (hc : faB c = false) :
    CurNoFa (m.insert k c) := by
  intro k' v h
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · cases h; exact hc
  · exact hm k' v h

/-- The location of a name under a map of `CurNoFa` is the name or no frame-array name. -/
theorem look_cases {m : Cur} (hm : CurNoFa m) (n : String) :
    look m n = n ∨ faB (look m n) = false := by
  unfold look
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : m[n]? with
  | none => exact Or.inl rfl
  | some v => exact Or.inr (hm n v h)

/-- The names of a renamed operand are names of the operand or no frame-array names. -/
theorem opNames_renOp {m : Cur} (hm : CurNoFa m) {abi : IsaAbi} (a : LOperand) :
    ∀ n ∈ opNames (renOp m a abi), n ∈ opNames a ∨ faB n = false := by
  intro n hn
  cases a with
  | reg x =>
    by_cases hl : isLoc x abi = true
    · simp only [renOp, hl, ite_true, opNames, List.mem_singleton] at hn
      subst hn
      rcases look_cases hm x with h | h
      · exact Or.inl (by rw [h]; simp [opNames])
      · exact Or.inr h
    · simp only [renOp, hl, Bool.false_eq_true, ite_false] at hn
      exact Or.inl hn
  | _ => exact Or.inl hn

/-- A materialized instruction of `goAcc` at a destination that is no frame-array name keeps
    `NoFaI`. -/
theorem noFa_mat {m : Cur} (hm : CurNoFa m) {abi : IsaAbi} {i : FI} (hi : NoFaI i.toL)
    {c : String} (hc : faB c = false) :
    NoFaI (⟨i.ii, c, i.opn, i.srcs.map (fun o => renOp m o abi)⟩ : FI).toL := by
  intro n hn
  rcases mem_instrNames_toL.mp hn with rfl | ⟨a', ha', hn⟩
  · exact hc
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rcases opNames_renOp hm a n hn with h | h
    · exact hi n (mem_instrNames_toL.mpr (Or.inr ⟨a, ha, h⟩))
    · exact h

/-- **The checked materialization of a run keeps `NoFaI`**, when no register of the pool is a
    frame-array name. -/
theorem goAcc_noFa {abi : IsaAbi} (hpool : ∀ c, isPool c abi = true → faB c = false)
    (lend : List String) :
    ∀ (ann : List (FI × List String)) (m : Cur) (cs : List String) (acc out : List FI),
      goAcc lend m ann cs acc abi = some out → CurNoFa m → (∀ j ∈ acc, NoFaI j.toL) →
      (∀ p ∈ ann, NoFaI p.1.toL) → ∀ j ∈ out, NoFaI j.toL := by
  intro ann
  induction ann with
  | nil =>
    intro m cs acc out h _ hacc _ j hj
    cases cs with
    | cons _ _ => simp [goAcc] at h
    | nil =>
      simp only [goAcc] at h
      split at h
      · cases h; exact hacc j (by simpa using hj)
      · cases h
  | cons p rest ih =>
    intro m cs acc out h hm hacc hann j hj
    obtain ⟨i, la⟩ := p
    have hi : NoFaI i.toL := hann (i, la) List.mem_cons_self
    have hrest : ∀ p ∈ rest, NoFaI p.1.toL := fun p hp => hann p (List.mem_cons_of_mem _ hp)
    have hd : faB i.d = false := hi i.d (mem_instrNames_toL.mpr (Or.inl rfl))
    cases cs with
    | nil => simp [goAcc] at h
    | cons c cs =>
      simp only [goAcc] at h
      split at h
      · split at h
        · split at h
          · rename_i hok
            have hc : faB c = false := by
              simp only [Bool.and_eq_true, okLoc, Bool.or_eq_true, beq_iff_eq] at hok
              rcases hok.1 with h' | h'
              · exact hpool c h'
              · rw [h']; exact hd
            split at h
            · exact ih _ cs acc out h (curNoFa_insert hm hc) hacc hrest j hj
            · split at h
              · exact ih _ cs acc out h hm hacc hrest j hj
              · split at h
                · refine ih _ cs _ out h (curNoFa_insert hm hc) ?_ hrest j hj
                  intro k hk
                  rcases List.mem_cons.mp hk with rfl | hk
                  · exact noFa_mat hm hi hc
                  · exact hacc k hk
                · cases h
          · cases h
        · split at h
          · refine ih _ cs _ out h hm ?_ hrest j hj
            intro k hk
            rcases List.mem_cons.mp hk with rfl | hk
            · exact noFa_mat hm hi hd
            · exact hacc k hk
          · cases h
      · cases h

/-- **The re-allocation of a run keeps `NoFaI`.** -/
theorem reallocRun_noFa {abi : IsaAbi} (hpool : ∀ c, isPool c abi = true → faB c = false)
    (lend : List String) (is : List FI) (h : ∀ i ∈ is, NoFaI i.toL) :
    ∀ j ∈ reallocRun lend is abi, NoFaI j.toL := by
  unfold reallocRun reallocWith
  split
  · rename_i out hf
    obtain ⟨cs, _, hcs⟩ := List.exists_of_findSome?_eq_some hf
    exact goAcc_noFa hpool lend _ {} cs [] out hcs curNoFa_empty (by simp)
      (fun p hp => h p.1 (annotate_fst lend is p hp))
  · exact h

/-- At `x86Abi` no register of the pool is a frame-array name. -/
theorem faB_of_isPool_x86 {c : String} (h : isPool c = true) : faB c = false := by
  rw [isPool_x86] at h
  simp only [Bool.and_eq_true] at h
  exact faB_of_isPhysGP h.1.1

/-- **The register re-allocation keeps `NoFaI`.** -/
theorem noFa_reallocBody (res : List String) {b : Lcmd} (h : ∀ j ∈ b, NoFaI j) :
    ∀ j ∈ reallocBody res b, NoFaI j := by
  have hps : ∀ p ∈ pieces b, ∀ j ∈ Piece.toLcmd p, NoFaI j := by
    intro p hp j hj
    exact h j (by
      rw [← pieces_flatten b]
      exact List.mem_flatten.mpr ⟨Piece.toLcmd p, List.mem_map_of_mem hp, hj⟩)
  unfold reallocBody
  dsimp only
  generalize pieces b = ps at hps
  induction ps with
  | nil => intro j hj; simp at hj
  | cons p ps ih =>
    intro j hj
    have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    rw [List.foldr_cons] at hj
    split at hj
    · rename_i is
      rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
        exact reallocRun_noFa (fun _ hc => faB_of_isPool_x86 hc) _ is
          (fun i hi => hps (.run is) (by simp) i.toL (List.mem_map_of_mem hi)) k hk
      · exact ih' j hj
    · rename_i li
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hps (.bar j) (by simp) j (by simp [Piece.toLcmd])
      · exact ih' j hj

end Realloc

/-! ## 5. The two-address legalisation and the compare reload -/

section Print

open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (IsaAbi)
open CatCrypt.Crypto.SecureCompilation.X86Backend.TwoAddrLegalize (twoAddrBody scratchSave
  x86Data)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CmpSpillReload (cmpReload cmpReloadI)

/-- **The two-address legalisation keeps `NoFaI`**: it writes names of the instruction, the
    scratch register and its save slot. -/
theorem noFa_twoAddrBody {b : Lcmd} (h : ∀ j ∈ b, NoFaI j) :
    ∀ j ∈ twoAddrBody b x86Data, NoFaI j := by
  intro r hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  intro n hn
  rcases names_legalizeInstr _ i r hr n hn with h' | h'
  · exact h i hi n h'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl
    · decide +kernel
    · decide +kernel

/-- **The compare reload keeps `NoFaI`**, when its reload register is no frame-array name. -/
theorem noFa_cmpReload {abi : IsaAbi} (hab : faB abi.reload = false) {b : Lcmd}
    (h : ∀ j ∈ b, NoFaI j) : ∀ j ∈ cmpReload b abi, NoFaI j := by
  intro r hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  unfold cmpReloadI at hr
  split at hr
  · rename_i opn d s heq
    obtain ⟨a, he⟩ := spillCmp?_eq heq
    have key : ∀ n, n ∈ instrNames i.li_i ∨ n ∈ [abi.reload] → faB n = false := by
      intro n hn
      rcases hn with hn | hn
      · exact h i hi n hn
      · rw [List.mem_singleton] at hn
        subst hn
        exact hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · intro n hn
      refine key n ?_
      rw [he]
      exact names_of_subset (by simp [List.subset_def]) n hn
    · intro n hn
      refine key n ?_
      rw [he]
      exact names_of_subset (by simp [List.subset_def]) n hn
  · rw [List.mem_singleton] at hr
    subst hr
    exact h r hi

end Print

/-! ## 6. The high-product fusion -/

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
          · exact faB_ite (faB_scratchResolve he hd) hd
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

/-! ## 7. The printed body -/

section Chain

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate (postBody printedBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.TwoAddrLegalize (x86Data)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotArrOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW (baseR)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (faSlotsOf slotArrR baseRF)

/-- **The fusion post-pass keeps `NoFaI`.** -/
theorem noFa_postBody {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) : ∀ j ∈ postBody b0, NoFaI j :=
  forall_sublist (deadWriteRet_sublist _)
    (noFa_fuseMulHiAux b0 [] [] (by simp [EnvNoFa]) (by simp) h)

/-- **No instruction of the printed body of an allocated body of `NoFaI` instructions names a
    frame array.** -/
theorem noFa_printedBody (res : List String) {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) :
    ∀ j ∈ printedBody res b0, NoFaI j :=
  noFa_cmpReload (by decide +kernel)
    (noFa_twoAddrBody (noFa_reallocBody res (noFa_foldIndexedBody
      (noFa_optimizeBasicBlocks (noFa_postBody h)))))

/-- **No instruction of the trimmed printed body names a frame array.** -/
theorem noFa_frameTrim_printedBody (res : List String) {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) :
    ∀ j ∈ frameTrim (printedBody res b0), NoFaI j :=
  forall_sublist (frameTrim_sublist _) (noFa_printedBody res h)

/-- A body of `NoFaI` instructions has no frame-array name. -/
theorem faB_bodyNamesI {b : Lcmd} (h : ∀ j ∈ b, NoFaI j) :
    ∀ q ∈ bodyNamesI b, faB q = false := by
  intro q hq
  obtain ⟨j, hj, hn⟩ := List.mem_flatMap.mp hq
  exact h j hj q hn

/-- **The printed body has no frame array** when the allocated body has no frame-array
    name. -/
theorem faSlotsOf_printedBody (res : List String) {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) :
    faSlotsOf (printedBody res b0) = [] :=
  FrameSlotMap.faSlotsOf_eq_nil (faB_bodyNamesI (noFa_printedBody res h))

/-- **The trimmed printed body has no frame array** when the allocated body has no
    frame-array name. -/
theorem faSlotsOf_frameTrim_printedBody (res : List String) {b0 : Lcmd}
    (h : ∀ j ∈ b0, NoFaI j) : faSlotsOf (frameTrim (printedBody res b0)) = [] :=
  FrameSlotMap.faSlotsOf_eq_nil (faB_bodyNamesI (noFa_frameTrim_printedBody res h))

/-- **The slot map with frame arrays at the printed body is `slotArrOf`** when the allocated
    body has no frame-array name. -/
theorem slotArrR_printedBody (σ : AbiLayout) (nm : String → String) (res : List String)
    {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) :
    slotArrR σ nm (printedBody res b0) = slotArrOf σ nm :=
  FrameSlotMap.slotArrR_eq_of_nil σ nm (faSlotsOf_printedBody res h)

/-- **The slot map with frame arrays at the trimmed printed body is `slotArrOf`** when the
    allocated body has no frame-array name. -/
theorem slotArrR_frameTrim_printedBody (σ : AbiLayout) (nm : String → String)
    (res : List String) {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) :
    slotArrR σ nm (frameTrim (printedBody res b0)) = slotArrOf σ nm :=
  FrameSlotMap.slotArrR_eq_of_nil σ nm (faSlotsOf_frameTrim_printedBody res h)

/-- **The entry bases with frame arrays at the printed body are `baseR`** when the allocated
    body has no frame-array name. -/
theorem baseRF_printedBody (σ : AbiLayout) (sa : AState) (ps : List (String × String))
    (res : List String) {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) :
    baseRF σ sa ps (printedBody res b0) = baseR σ sa ps :=
  FrameSlotMap.baseRF_eq_of_noFa σ sa ps (faB_bodyNamesI (noFa_printedBody res h))

/-- **The entry bases with frame arrays at the trimmed printed body are `baseR`** when the
    allocated body has no frame-array name. -/
theorem baseRF_frameTrim_printedBody (σ : AbiLayout) (sa : AState)
    (ps : List (String × String)) (res : List String) {b0 : Lcmd} (h : ∀ j ∈ b0, NoFaI j) :
    baseRF σ sa ps (frameTrim (printedBody res b0)) = baseR σ sa ps :=
  FrameSlotMap.baseRF_eq_of_noFa σ sa ps (faB_bodyNamesI (noFa_frameTrim_printedBody res h))

end Chain

/-! ## 8. The printed body of the region route -/

section Route

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate (regionAllocFn
  regionLprogC_lp_funcs firstBody_printedLprog_regionPostFuse)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotArrOf)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR)

/-- **The slot map with frame arrays at the first printed body of the region route is
    `slotArrOf`.** For the allocated program `P` of `regionLprogC` without a callee, at a
    result other than one register and an export `r` that the webs pass leaves unchanged, and
    the first body `b` of its printed program, `slotArrR σ nm b = slotArrOf σ nm` when the
    program has no frame roots and the allocated function `regionAllocFn` has no frame-array
    name. -/
theorem slotArrR_printed (a : AbiNames) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (ex : List String) {r : Exported} {fd0 : Lfundef}
    (hr : exportR Γ.length a.fname p Γ.length 0 = some r)
    (hfd : exportRLfundef a.fname p = some fd0) (hts : ∀ w, ts ≠ [.reg w])
    (hwe : regionWebs ex r = r) {P : Lprog} {cert : List (String × String)}
    (hP : regionLprogC a p none ex noSplit = some (P, cert))
    (hnil : RegionAllocMapAlign.NoFrameRootsC a p ex)
    {b : Lcmd} (hb : firstBody (printedLprog P) = some b)
    (hA : ∀ j ∈ (regionAllocFn a ts r fd0).lfd_body, NoFaI j)
    (σ : AbiLayout) (nm : String → String) :
    slotArrR σ nm b = slotArrOf σ nm := by
  obtain ⟨P0, rfl, hP0⟩ := regionLprogC_lp_funcs a p ex hr hfd hts hP hnil
  rw [regionWebsAt_none, hwe] at hP0
  rw [firstBody_printedLprog_regionPostFuse hP0, Option.some.injEq] at hb
  subst hb
  exact slotArrR_printedBody σ nm _ hA

end Route

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted
