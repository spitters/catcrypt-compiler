/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom

/-!
# The body the allocation certifies names no frame array

A frame-array name `fa.<o>.<n>` (`faB`) begins with the character `f`. The names of a region
export begin with `r` or `L` (export register names) or `a` (argument names); the passes
that build the body `regionAllocBody` from the export add the liveness name `%livepin`, the
registers `rcopy.i` and `rcopy.t` of the result copy, versions `D#c<j>` of the result buffer
`D`, web names `x#w<n>`, and otherwise rename a name to a name of the code or to the result
buffer. No name of the body therefore begins with `f`, and none is a frame-array name.

## Main definitions

* `HF` — a name whose first character is not `f`.
* `NamesHF` — every name of an instruction is `HF`.

## Main results

* `namesHF_regionAllocBody` — every name of the body the allocation certifies is `HF`.
* `faB_allocCertNames_regionAllocBody` — no name the allocation certifies is a frame-array
  name.
* `faB_allocCertNames_of_regionExp` — the same at a region export of a program without
  `call` that passes `regionExportableB`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocNoFa

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames regDefs)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.X86Backend.TwoAddrLegalize (x86Data)
open RegionAllocMapComplete RegionExportDefInit RegionAllocMapAlign RegionAllocMapLive
  RegionAllocMapDom
open JasminLsemExportRewrites (instrNames opNames)

/-! ## 1. Names that do not begin with `f` -/

/-- A name whose first character is not `f`. -/
def HF (x : String) : Prop := x.toList.head? ≠ some 'f'

/-- Every name of the instruction is `HF`. -/
def NamesHF (w : LinstrR) : Prop := ∀ x ∈ instrNames w, HF x

/-- An `HF` name is no frame-array name. -/
theorem faB_of_hf {x : String} (h : HF x) : faB x = false := faB_of_head_ne h

/-- Appending a suffix keeps `HF` when the prefix is not empty, and otherwise when the
    suffix is `HF`. -/
theorem hf_append {x s : String} (hx : HF x) (hs : x = "" → HF s) : HF (x ++ s) := by
  unfold HF at *
  rw [String.toList_append]
  cases h : x.toList with
  | nil =>
    have hx0 : x = "" := String.toList_eq_nil_iff.mp h
    simpa using hs hx0
  | cons c t => rw [h] at hx; simpa using hx

theorem hf_argName (j : Nat) : HF (argName j) := by
  simp [HF, argName, String.toList_append]

theorem hf_of_exportRegName {x : String} (h : ExportRegName x) : HF x := by
  rcases h with h | h <;> rw [HF, h] <;> decide

theorem hf_livepin : HF "%livepin" := by unfold HF; simp_all

theorem hf_empty : HF "" := by unfold HF; simp_all

theorem hf_hashC : HF "#c" := by unfold HF; simp_all

theorem hf_hashW : HF "#w" := by unfold HF; simp_all

theorem hf_copyName {D : String} (hD : HF D) (j : Nat) : HF (copyName D j) := by
  unfold copyName
  split
  · exact hD
  · refine hf_append (hf_append hD fun _ => hf_hashC) fun h => ?_
    have := congrArg String.length h
    simp at this

theorem hf_web {x : String} (hx : HF x) (n : Nat) : HF (x ++ "#w" ++ toString n) := by
  refine hf_append (hf_append hx fun _ => hf_hashW) fun h => ?_
  have := congrArg String.length h
  simp at this

/-! ## 2. The export -/

/-- **The names of the export are `HF`**: a name an instruction of the export writes is an
    export register name, and a name it reads is written on every path to it or is an
    argument name. -/
theorem exportR_namesHF (fn : String) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true) (hc : p.callFree = true)
    {r : Exported} (h : exportR Γ.length fn p Γ.length 0 x86Data = some r) :
    ∀ i ∈ r.code, NamesHF i.1 := by
  obtain ⟨D, hC, -⟩ := exportR_cert fn p h
  have hreach := (exportR_fwdReach Γ.length fn p h).1
  have hdef := exportR_defNames Γ.length fn p _ _ r h
  have hsym := exportR_symReads Γ.length fn p hp hc h
  intro i hi x hx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
  have hkl : k < r.code.length := (List.getElem?_eq_some_iff.mp hk).1
  cases hw : i.1 with
  | Lopn ds o ss =>
      rw [hw] at hx
      simp only [instrNames, List.flatMap_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hf_of_exportRegName (hdef i hi x (by rw [hw]; exact hx))
      · rcases hC.use k i hk x (by rw [hw]; exact hx) with hD | hE
        · obtain ⟨ks, hks⟩ := (hreach k hkl.le).path
          obtain ⟨j, -, i', hj, hx'⟩ := hC.written hks x hD
          exact hf_of_exportRegName (hdef i' (List.mem_of_getElem? hj) x hx')
        · rcases hE with ⟨j, -, rfl⟩ | ⟨i', hi', hx'⟩
          · exact hf_argName j
          · rw [hsym i' hi'] at hx'
            cases hx'
  | _ => rw [hw] at hx; simp [instrNames] at hx

/-- The returned operands of the export are registers with `HF` names. -/
theorem exportR_resHF (fn : String) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) {r : Exported}
    (h : exportR Γ.length fn p Γ.length 0 x86Data = some r) :
    ∀ o ∈ r.res, ∃ x, o = .reg x ∧ HF x := by
  intro o ho
  obtain ⟨x, rfl, hx⟩ := (exportR_blk Γ.length fn p Γ.length 0 r h le_rfl).1 o ho
  refine ⟨x, rfl, ?_⟩
  rcases hx with ⟨j, -, rfl⟩ | ⟨j, -, -, rfl⟩
  · exact hf_argName j
  · exact hf_of_exportRegName (exportRegName_regName j)

/-! ## 3. The renamings -/

/-- A renaming that sends every `HF` name to an `HF` name. -/
def RenHF (σ : String → String) : Prop := ∀ x, HF x → HF (σ x)

theorem namesHF_of_under {σ : String → String} (hσ : RenHF σ) {w w' : LinstrR}
    (h : NamesHF w) (hu : Under σ w w') : NamesHF w' := by
  intro x hx
  rcases hu x hx with hx | ⟨y, hy, rfl⟩
  · exact h x hx
  · exact hσ y (h y hy)

/-- The renaming of the array positions keeps the names of an instruction of the shape
    `ShapeB` `HF` under a renaming `RenHF`. -/
theorem namesHF_renArr {σ : String → String} (hσ : RenHF σ) {i : LinstrRM} (hs : ShapeB i.1)
    (h : NamesHF i.1) : NamesHF (X86Backend.ImageCoalesceCfg.renArr σ i).1 := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
      have ho : MnemB o := hs.2 ds o ss rfl
      unfold X86Backend.ImageCoalesceCfg.renArr
      split
      all_goals first
        | (simp only [X86Backend.ImageCoalesceCfg.renCallW, shadowCall?_of_mnemB ho]; exact h)
        | exact namesHF_of_under hσ h (under_renLoad σ _)
        | exact namesHF_of_under hσ h (under_renStore σ _)
        | exact namesHF_of_under hσ h (under_renZero σ _)
        | exact namesHF_of_under hσ h (under_renStoreImm σ _)
  | _ =>
      unfold X86Backend.ImageCoalesceCfg.renArr
      split <;> exact h

/-- **The coalescing renaming keeps `HF`**: on code of the shape `ShapeB` with `HF` names,
    the alias table sends the destination of a store to the image of its base. -/
theorem renHF_aliasTab (outs : List (String × Nat)) {C : List LinstrRM}
    (hC : ∀ i ∈ C, ShapeB i.1 ∧ NamesHF i.1) :
    RenHF (canonMemrefName (X86Backend.ImageStraightRoute.aliasTab outs C)) := by
  suffices h : ∀ (L : List LinstrRM) (m : Std.HashMap String String),
      (∀ i ∈ L, ShapeB i.1 ∧ NamesHF i.1) → RenHF (canonMemrefName m) →
        RenHF (canonMemrefName (L.foldl (X86Backend.ImageStraightRoute.aliasStepO outs) m)) from
    h C {} hC fun x hx => by simpa [canonMemrefName] using hx
  intro L
  induction L with
  | nil => exact fun _ _ hm => hm
  | cons i L ih =>
    intro m hL hm
    rw [List.foldl_cons]
    refine ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj)) ?_
    obtain ⟨hs, hn⟩ := hL i List.mem_cons_self
    unfold X86Backend.ImageStraightRoute.aliasStepO
    rw [shadowCall?_of_shapeB hs]
    dsimp only
    split
    · next dst opn base _ _ rest heq =>
      have hb : HF base := hn base (by rw [heq]; exact base_mem_instrNames)
      split_ifs
      · intro x hx
        unfold canonMemrefName
        rw [Std.HashMap.getD_insert]
        split
        · exact hm base hb
        · exact hm x hx
      · exact hm
    · next dst opn base rest heq =>
      have hb : HF base := hn base (by rw [heq]; simp [instrNames, opNames])
      split_ifs
      · intro x hx
        unfold canonMemrefName
        rw [Std.HashMap.getD_insert]
        split
        · exact hm base hb
        · exact hm x hx
      · exact hm
    · exact hm

/-- **The store-thread alias map keeps `HF`** on a body with `HF` names. -/
theorem renHF_arrChainAlias {body : Lcmd} (h : ∀ i ∈ body, NamesHF i.li_i) :
    RenHF (canonMemrefName (arrChainAlias body)) := by
  have key : ∀ (L : Lcmd) (l : List (String × String)), (∀ i ∈ L, NamesHF i.li_i) →
      (∀ x, HF x → HF ((l.lookup x).getD x)) →
        ∀ x, HF x → HF (((L.foldl X86Backend.PhysAbiShape.aliasStepL l).lookup x).getD x) := by
    intro L
    induction L with
    | nil => exact fun _ _ hl => hl
    | cons i L ih =>
      intro l hL hl
      rw [List.foldl_cons]
      refine ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj)) ?_
      have hn := hL i List.mem_cons_self
      unfold X86Backend.PhysAbiShape.aliasStepL
      split
      · next dst opn base _ _ rest heq =>
        have hb : HF base := hn base (by rw [heq]; exact base_mem_instrNames)
        split_ifs
        · intro x hx
          simp only [List.lookup]
          split
          · exact hl base hb
          · exact hl x hx
        · exact hl
      · exact hl
  intro x hx
  unfold canonMemrefName
  rw [(X86Backend.PhysAbiShape.arrChainAlias_spec body).1 x]
  exact key body [] h (fun y hy => by simpa using hy) x hx

/-- The store-thread canonicalization keeps the names of a body `HF`. -/
theorem namesHF_canonicalizeMemrefThread {body : Lcmd} (h : ∀ i ∈ body, NamesHF i.li_i) :
    ∀ i ∈ canonicalizeMemrefThread body, NamesHF i.li_i := by
  have hm := renHF_arrChainAlias h
  intro i hi
  unfold canonicalizeMemrefThread at hi
  dsimp only at hi
  split at hi
  · exact h i hi
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    split
    · rename_i ds o ss heq
      have hn := h j hj
      rw [heq] at hn
      intro x hx
      simp only [instrNames, List.flatMap_append, List.flatMap_map,
        opNames_canonMemrefOperand, List.mem_append, List.mem_flatMap, List.mem_map] at hx
      rcases hx with ⟨a, ha, y, hy, rfl⟩ | ⟨a, ha, y, hy, rfl⟩
      · exact hm y (hn y (List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hy⟩))
      · exact hm y (hn y (List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hy⟩))
    · exact h j hj

/-! ## 4. The liveness instructions and the result copy -/

/-- The names a list of instructions reads before it writes them are read names. -/
theorem exists_regReads_of_mem_regExposed {is : List LinstrR} {x : String}
    (hx : x ∈ regExposed is) :
    ∃ i ∈ is, x ∈ regReads i := by
  have key : ∀ (L : List LinstrR) (acc : List String × List String),
      (∀ y ∈ acc.1, ∃ i ∈ is, y ∈ regReads i) → (∀ i ∈ L, i ∈ is) →
      ∀ y ∈ (L.foldl (fun (acc : List String × List String) i =>
        (acc.1 ++ ((regReads i).filter fun x => !acc.2.contains x && !acc.1.contains x).eraseDups,
          acc.2 ++ regWrites i)) acc).1, ∃ i ∈ is, y ∈ regReads i := by
    intro L
    induction L with
    | nil => exact fun _ h _ => h
    | cons i L ih =>
      intro acc hacc hL
      rw [List.foldl_cons]
      refine ih _ (fun y hy => ?_) (fun j hj => hL j (List.mem_cons_of_mem _ hj))
      rcases List.mem_append.mp hy with hy | hy
      · exact hacc y hy
      · rw [List.mem_eraseDups] at hy
        exact ⟨i, hL i List.mem_cons_self, (List.mem_filter.mp hy).1⟩
  exact key is ([], []) (fun _ h => by cases h) (fun _ h => h) x hx

theorem namesHF_livepinOps {ss : List LOperand} (h : ∀ o ∈ ss, ∀ x ∈ opNames o, HF x) :
    NamesHF (.Lopn [.reg "%livepin"] "LIVEPIN" ss) := by
  intro x hx
  obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp ho with ho | ho
  · rw [List.mem_singleton.mp ho] at hx
    rw [show x = "%livepin" from List.mem_singleton.mp hx]
    exact hf_livepin
  · exact h o ho x hx

theorem namesHF_livepin {ns : List String} (h : ∀ x ∈ ns, HF x) :
    NamesHF (.Lopn [.reg "%livepin"] "LIVEPIN" (ns.map LOperand.reg)) := by
  refine namesHF_livepinOps fun o ho x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
  rw [show x = y from List.mem_singleton.mp hx]
  exact h y hy

/-- The liveness instructions at the back edges keep the names of the code `HF`. -/
theorem namesHF_backEdgePins {C : List LinstrRM} (h : ∀ i ∈ C, NamesHF i.1) :
    ∀ i ∈ backEdgePins C, NamesHF i.1 := by
  have hpin : ∀ k l, ∀ i ∈ backEdgePin (liveRegTab C []) C k l, NamesHF i.1 := by
    intro k l i hi
    unfold backEdgePin at hi
    dsimp only at hi
    split at hi
    · rename_i p _
      split at hi
      · rw [List.mem_singleton.mp hi]
        refine namesHF_livepin fun x hx => ?_
        unfold backEdgePinNames at hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨w, hw, hx⟩ := exists_regReads_of_mem_regExposed hx
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
          exact h j (List.mem_of_mem_drop (List.mem_of_mem_take hj)) x
            (regReads_sub_instrNames hx)
        · obtain ⟨j, hj, hx⟩ := mem_useNames_of_liveRegTab (List.mem_filter.mp hx).1
          exact h j hj x (useNames_sub_instrNames hx)
      · cases hi
    · cases hi
  intro i hi
  obtain ⟨⟨j, k⟩, hjk, hi⟩ := List.mem_flatMap.mp hi
  have hj : j ∈ C := List.fst_mem_of_mem_zipIdx hjk
  dsimp only at hi
  split at hi
  all_goals first
    | (rw [List.mem_singleton.mp hi]; exact h j hj)
    | (rcases List.mem_append.mp hi with hi | hi
       · exact hpin _ _ i hi
       · rw [List.mem_singleton.mp hi]; exact h j hj)

theorem namesHF_resCopyCode {src D : String} (hs : HF src) (hD : HF D) (m : Nat) :
    ∀ i ∈ resCopyCode src D m, NamesHF i.1 := by
  intro i hi
  obtain ⟨j, -, hi⟩ := List.mem_flatMap.mp hi
  simp only [resCopyStep, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hi1 : HF copyIdx := by unfold HF copyIdx; simp_all
  have hi2 : HF copyTmp := by unfold HF copyTmp; simp_all
  rcases hi with rfl | rfl | rfl <;> intro x hx <;>
    simp only [movImmI, movI, instrNames, opNames, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
  · rcases hx with rfl; exact hi1
  · rcases hx with rfl | rfl | rfl
    · exact hi2
    · exact hs
    · exact hi1
  · rcases hx with rfl | rfl | rfl | rfl
    · exact hf_copyName hD _
    · exact hf_copyName hD _
    · exact hi1
    · exact hi2

/-- The array result copy keeps names `HF` when every returned operand is a register with an
    `HF` name and the output array name is `HF`. -/
theorem namesHF_regionLprogCopy (a : AbiNames) (ts : List JasminTy) (code : List LinstrRM)
    {res : List LOperand} (hres : ∀ o ∈ res, ∃ x, o = .reg x ∧ HF x) (hout : HF a.outArg) :
    ∀ i ∈ regionLprogCopy a none ts code res, NamesHF i.1 := by
  intro i hi
  unfold regionLprogCopy at hi
  split at hi
  · rename_i t
    split at hi
    · rename_i src D m hc
      unfold resCopyOf at hc
      split at hc
      · rename_i w m' op
        split_ifs at hc with hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        obtain ⟨x, hx, hne⟩ := hres op (List.mem_singleton_self op)
        subst hx
        exact namesHF_resCopyCode hne hout _ i hi
      · cases hc
    · cases hi
  · cases hi

/-- **The coalescing renaming at a result alias keeps `HF`** when the result buffer of the
    alias is `HF`. -/
theorem renHF_resAliasTab (outs : List (String × Nat)) {rr : Option (String × String)}
    {C : List LinstrRM} (hC : ∀ i ∈ C, ShapeB i.1 ∧ NamesHF i.1)
    (hrr : ∀ D src, rr = some (D, src) → HF D) :
    RenHF (canonMemrefName (resAliasTab outs rr C)) := by
  have h0 := renHF_aliasTab outs hC
  cases rr with
  | none => exact h0
  | some p =>
    obtain ⟨D, src⟩ := p
    intro x hx
    change HF (X86Backend.ImageStraightRoute.chainAliasRes outs D src C x)
    rw [X86Backend.ImageStraightRoute.chainAliasRes_apply]
    split
    · split_ifs
      · exact hrr D src rfl
      · exact h0 x hx
    · exact h0 x hx

/-- The result buffer of the result alias of a region export is the output array name. -/
theorem resAliasOf_hf {D? : String} {ts : List JasminTy} {res : List LOperand}
    (hD : HF D?) : ∀ D src, resAliasOf none (some D?) ts res = some (D, src) → HF D := by
  intro D src h
  unfold resAliasOf at h
  split at h
  · split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    grind
  · cases h

/-- The code `regionAllocCodeBase` keeps the names `HF`. -/
theorem namesHF_regionAllocCodeBase {C : List LinstrRM} {rr : Option (String × String)}
    (hC : ∀ i ∈ C, ShapeB i.1 ∧ NamesHF i.1) (hrr : ∀ D src, rr = some (D, src) → HF D) :
    ∀ i ∈ regionAllocCodeBase C [] rr, NamesHF i.1 := by
  refine namesHF_backEdgePins fun i hi => ?_
  rcases mem_pinSelfMoves hi with hp | ⟨t, a, z, sc, w, n, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩
  all_goals
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hp
    have hne := namesHF_renArr (renHF_resAliasTab [] hC hrr) (hC j hj).1 (hC j hj).2
    rw [hje] at hne
  · exact hne
  · intro x hx
    simp only [selfPinLoad, instrNames, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, opNames, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact hne _ (by simp [instrNames, opNames])
  · intro x hx
    simp only [selfPinStore, instrNames, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, opNames, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hf_livepin
    all_goals exact hne _ (by simp [instrNames, opNames])

open RegionAllocMapDom (namesQ_allocPrep namesQ_placeChain) in
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat (bodyName) in
/-- **The code given to the allocation keeps the names
    `HF`.** -/
theorem namesHF_regionAllocCode {keep : List String} {C : List LinstrRM}
    {rr : Option (String × String)}
    (hC : ∀ i ∈ C, ShapeB i.1 ∧ RegionAllocNoFa.NamesHF i.1)
    (hrr : ∀ D src, rr = some (D, src) → RegionAllocNoFa.HF D) :
    ∀ i ∈ regionAllocCode keep C [] rr, RegionAllocNoFa.NamesHF i.1 :=
  namesQ_allocPrep (Q := RegionAllocNoFa.HF)
    (fun m => by simp [RegionAllocNoFa.HF, bodyName, String.toList_append])
    RegionAllocNoFa.hf_livepin
    (namesQ_placeChain (RegionAllocNoFa.namesHF_regionAllocCodeBase hC hrr))

/-- The names the liveness instruction at entry reads are argument names. -/
theorem entryPinNames_hf (a : AbiNames) (C : List LinstrRM) :
    ∀ x ∈ entryPinNames a C, HF x := by
  intro x hx
  unfold entryPinNames at hx
  dsimp only at hx
  rcases List.mem_append.mp hx with hx | hx
  · split at hx
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨nm, -, hnm⟩ := List.mem_filterMap.mp hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hnm
      have := List.find?_some hq'
      simp only [beq_iff_eq] at this
      rw [← this]
      exact hf_argName _
    · cases hx
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    exact hf_argName j

/-! ## 5. The body the allocation certifies -/

/-- **The names of the body the allocation certifies are `HF`** when the export has the shape
    `ShapeB` and `HF` names, its returned operands are registers with `HF` names and the
    output array name is `HF`. -/
theorem namesHF_regionAllocBody (a : AbiNames) (nArgs : Nat) (ts : List JasminTy)
    (r : Exported) (hr : ∀ i ∈ r.code, ShapeB i.1 ∧ NamesHF i.1)
    (hres : ∀ o ∈ r.res, ∃ x, o = .reg x ∧ HF x) (hout : HF a.outArg) :
    ∀ i ∈ regionAllocBody a nArgs ts r, NamesHF i.li_i := by
  have hC : ∀ i ∈ r.code ++ regionLprogCopy a none ts r.code r.res,
      ShapeB i.1 ∧ NamesHF i.1 := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hr i hi
    · exact ⟨shapeB_regionLprogCopy a ts r.code r.res i hi,
        namesHF_regionLprogCopy a ts r.code hres hout i hi⟩
  have hac := namesHF_regionAllocCode (keep := allocKeep ts r.res)
    (rr := resAliasOf none (some a.outArg) ts r.res) hC
    (resAliasOf_hf hout)
  have hsac := shapeB_regionAllocCode (keep := allocKeep ts r.res)
    (rr := resAliasOf none (some a.outArg) ts r.res)
    fun i hi => (hC i hi).1
  have hbody : ∀ i ∈ (regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts
      r.code r.res)
      [] (resAliasOf none (some a.outArg) ts r.res)).map (fun i => (⟨0, i.1⟩ : Linstr))
        ++ [⟨0, .Lret⟩], NamesHF i.li_i ∧ ShapeB i.li_i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact ⟨hac j hj, hsac j hj⟩
    · rw [List.mem_singleton.mp hi]
      exact ⟨fun x hx => by simp [instrNames] at hx,
        shapeB_nonLopn (fun _ _ _ e => by cases e) (fun _ _ e => by cases e)⟩
  have hargs : ∀ n, ∀ o ∈ (List.range n).map (fun j => (.reg (argName j) : LOperand)),
      ∀ x ∈ opNames o, HF x := by
    intro n o ho x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ho
    rw [show x = argName j from List.mem_singleton.mp hx]
    exact hf_argName j
  intro i hi
  unfold regionAllocBody at hi
  split at hi
  · rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · rw [List.mem_singleton.mp hi]; exact namesHF_livepinOps (hargs _)
      · rw [expandCallShadows_of_shapeB fun j hj => (hbody j hj).2] at hi
        exact namesHF_canonicalizeMemrefThread (fun j hj => (hbody j hj).1) i hi
    · unfold resLivePin at hi
      split at hi
      · split at hi
        · rename_i rn hrn
          rw [List.mem_singleton.mp hi]
          refine namesHF_livepin (ns := [rn]) fun x hx => ?_
          rw [List.mem_singleton.mp hx]
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hrn)
          obtain ⟨y, rfl, hy⟩ := hres o ho
          exact hy
        · cases hi
      · cases hi
  · rcases List.mem_append.mp hi with hi | hi
    · split at hi
      · rw [List.mem_singleton.mp hi]; exact namesHF_livepinOps (hargs _)
      · cases hi
    · refine namesHF_canonicalizeMemrefThread (fun j hj => ?_) i hi
      rcases List.mem_append.mp hj with hj | hj
      · unfold arrBasePins at hj
        dsimp only at hj
        split at hj
        · cases hj
        · rw [List.mem_singleton.mp hj]
          exact namesHF_livepin (entryPinNames_hf a _)
      · exact (hbody j hj).1

/-- **No name the allocation certifies is a frame-array name**, under the hypotheses of
    `namesHF_regionAllocBody`. -/
theorem faB_allocCertNames_regionAllocBody (a : AbiNames) (nArgs : Nat) (ts : List JasminTy)
    (r : Exported) (hr : ∀ i ∈ r.code, ShapeB i.1 ∧ NamesHF i.1)
    (hres : ∀ o ∈ r.res, ∃ x, o = .reg x ∧ HF x) (hout : HF a.outArg) :
    ∀ n ∈ allocCertNames (regionAllocBody a nArgs ts r), faB n = false := by
  intro n hn
  obtain ⟨i, hi, hx⟩ := mem_instrNames_of_mem_bodyNames (List.mem_filter.mp hn).1
  exact faB_of_hf (namesHF_regionAllocBody a nArgs ts r hr hres hout i hi n hx)

/-! ## 6. At a region export -/

/-- **The names of a region export are `HF`**: the export by `exportR_namesHF`; a web name is
    a name of the code followed by `#w` and a number. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.Haxc.RegionExp.namesHF {fn : String}
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    {ex : List String} {r : Exported} (h : RegionExp fn p ex r)
    (hp : regionExportableB p = true) (hc : p.callFree = true) :
    ∀ i ∈ r.code, ShapeB i.1 ∧ NamesHF i.1 := by
  obtain ⟨r0, h0, hr | hr⟩ := h <;> subst r
  · exact fun i hi => ⟨(exportR_mnemDom _ _ p hp hc _ _ r0 h0 i hi).2.2,
      exportR_namesHF _ p hp hc h0 i hi⟩
  · exact RegionExportDefInit.forall_mem_regionWebs_web
      (P := fun i => ShapeB i.1 ∧ NamesHF i.1)
      (fun σ i hσ hi => ⟨shapeB_renArr σ hi.1, namesHF_renArr (fun x hx => by
        rcases hσ x with he | ⟨n, he⟩ <;> rw [he]
        · exact hx
        · exact hf_web hx n) hi.1 hi.2⟩) ex r0 (fun _ _ => none) (fun _ => none)
      (fun i hi => ⟨(exportR_mnemDom _ _ p hp hc _ _ r0 h0 i hi).2.2,
        exportR_namesHF _ p hp hc h0 i hi⟩)

/-- The returned operands of a region export are registers with `HF` names. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.Haxc.RegionExp.resHF {fn : String}
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    {ex : List String} {r : Exported} (h : RegionExp fn p ex r) :
    ∀ o ∈ r.res, ∃ x, o = .reg x ∧ HF x := by
  obtain ⟨r0, h0, -⟩ := id h
  rw [h.res h0]
  exact exportR_resHF _ p h0

/-- **No name the allocation certifies is a frame-array name** at a region export of a
    program without `call` that passes `regionExportableB`, for an output array name that
    does not begin with `f`. -/
theorem faB_allocCertNames_of_regionExp (a : AbiNames) {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} {p : NFProg jasminDialect Γ ts} {ex : List String} {r : Exported}
    (h : RegionExp a.fname p ex r) (hp : regionExportableB p = true)
    (hc : p.callFree = true) (hout : HF a.outArg) :
    ∀ n ∈ allocCertNames (regionAllocBody a Γ.length ts r), faB n = false :=
  faB_allocCertNames_regionAllocBody a Γ.length ts r (h.namesHF hp hc) h.resHF hout

/-- The output array name of the export names of the direct route is `HF`: it is an argument
    name or empty. -/
theorem hf_outArg_nfAbiNames (fname : String) (σ : AbiLayout) :
    HF (nfAbiNames fname σ).outArg := by
  change HF (((nfOutIdx σ).map argName).getD "")
  cases nfOutIdx σ with
  | none => exact hf_empty
  | some j => exact hf_argName j

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocNoFa
