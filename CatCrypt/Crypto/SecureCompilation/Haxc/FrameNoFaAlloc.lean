/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomNameAlloc
import CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSideAlloc
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom

/-!
# No frame-array name in the allocated body of the region route

The allocation `lfundefPhysAbiOfVirtCert` of a call-free body writes no frame-array name
`fa.<o>.<n>` (`faB`), when no argument register is one. Every name it writes is

* a name of the prologue, the further saves and the epilogue: the System V registers and
  their save slots `qsave.<reg>`;
* a name of the argument materialisation: an argument register, its frame slot, the reload
  scratch `R15`, or the allocated name `physNameForBody` of an argument name;
* a name of the expansion `physExpand` under the renaming through the allocation table, whose
  register names are allocated names `physRegName`: the renamed names, the reload scratches,
  a cell name `mem.<B>.<off>` and a frame slot of the base reload map;
* a name of the base reloads of the constant writes: `R14`, `R15`, a frame slot and a name the
  expansion wrote.

A compile-time array operand `.arr q n` contributes no name (`opNames`), so the names of the
allocator input do not reach the allocated body. On the region route without a callee, the
allocator input of `RegionPhysImgGate.regionAllocFn` is call-free for a program without `call`
that passes `regionExportableB`, so the allocated function has no frame-array name, and the
slot map with frame arrays at its first printed body is `slotArrOf`.

## Main definitions

* `OpN` — no name of the operand is a frame-array name.
* `LN` — every operand of every operation of a list is `OpN`.

## Main results

* `physExpand_opN` — the expansion under a renaming to `OpN` operands is of `OpN` operands.
* `noFa_lfundefPhysAbiOfVirtCert` — the call-free physical ABI export has no frame-array name.
* `noFa_regionAllocFn` — the allocated function of the region route has no frame-array name.
* `slotArrR_printed'` — `FrameNoFaPrinted.slotArrR_printed` without its hypothesis on the
  allocated function.
-/

set_option autoImplicit false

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

/-! ## 1. Operands without a frame-array name -/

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

/-! ## 2. The lowerings -/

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

/-! ## 3. The expansion -/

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

/-! ## 4. The allocated body -/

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

/-! ## 5. The region route -/

section Route

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate (regionAllocFn)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapAlign (regionAllocBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotArrOf)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR)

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
            (arrBasePins a (regionAllocCode (r.code ++ regionLprogCopy a none ts r.code r.res) []
            (resAliasOf none (some a.outArg) ts r.res))
              ++ ((regionAllocCode (r.code ++ regionLprogCopy a none ts r.code r.res) []
            (resAliasOf none (some a.outArg) ts r.res)).map
                (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩]))) := by
    unfold regionAllocBody
    split
    · exact absurd rfl (hts _)
    · rfl
  unfold regionAllocFn calleeAllocCert
  exact noFa_lfundefPhysAbiOfVirtCert _ _ _ [] (fun _ => none) _ _ true _ hb1 hcf habi

/-- **The slot map with frame arrays at the first printed body of the region route is
    `slotArrOf`.** For the allocated program `P` of `regionLprogC` without a callee, of a
    program without `call` and without frame roots that passes `regionExportableB`, at a
    result other than one
    register, names whose argument registers are no frame-array names and an export `r` that
    the webs pass leaves unchanged, and the first body `b` of its printed program,
    `slotArrR σ nm b = slotArrOf σ nm`. -/
theorem slotArrR_printed' (a : AbiNames) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) (ex : List String) {r : Exported} {fd0 : Lfundef}
    (hr : exportR Γ.length a.fname p Γ.length 0 = some r)
    (hfd : exportRLfundef a.fname p = some fd0) (hts : ∀ w, ts ≠ [.reg w])
    (hwe : regionWebs ex r = r) (habi : ∀ x ∈ a.abiArgs, faB x = false)
    {P : Lprog} {cert : List (String × String)}
    (hP : regionLprogC a p none ex noSplit = some (P, cert))
    (hnil : RegionAllocMapAlign.NoFrameRootsC a p ex)
    {b : Lcmd} (hb : firstBody (printedLprog P) = some b)
    (σ : AbiLayout) (nm : String → String) :
    slotArrR σ nm b = slotArrOf σ nm :=
  FrameNoFaPrinted.slotArrR_printed a p ex hr hfd hts hwe hP hnil hb
    (noFa_regionAllocFn a p hp hc hr hts fd0 habi) σ nm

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

/-- **`slotArrR_printed'` at the export names of the direct route**, without a hypothesis on
    the argument registers. -/
theorem slotArrR_printed'' (fname : String) (σ0 : AbiLayout) {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) (ex : List String) {r : Exported} {fd0 : Lfundef}
    (hr : exportR Γ.length (nfAbiNames fname σ0).fname p Γ.length 0 = some r)
    (hfd : exportRLfundef (nfAbiNames fname σ0).fname p = some fd0) (hts : ∀ w, ts ≠ [.reg w])
    (hwe : regionWebs ex r = r) {P : Lprog} {cert : List (String × String)}
    (hP : regionLprogC (nfAbiNames fname σ0) p none ex noSplit = some (P, cert))
    (hnil : RegionAllocMapAlign.NoFrameRootsC (nfAbiNames fname σ0) p ex)
    {b : Lcmd} (hb : firstBody (printedLprog P) = some b)
    (σ : AbiLayout) (nm : String → String) :
    slotArrR σ nm b = slotArrOf σ nm :=
  slotArrR_printed' _ p hp hc ex hr hfd hts hwe (faB_abiArgs_nfAbiNames fname σ0) hP hnil hb σ nm

end Route

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAlloc
