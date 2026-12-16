/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep

/-!
# The read-only check of a linked calling body

`RegionArrKeep.roKeepB` and `RegionArrKeep.regionROB` check the read-only regions of a
call-free body. `RegionArrKeep.noArrWriteB` inspects the stores `STOREIDX`, `ZEROARR` and
`STOREIMM` only, and a call of an out kernel writes its array result to the destination array
of the call. This module states the check of a calling body: on the image `callImg` of the
printed body, no store writes the array of a read-only region, and no call with an array result
has that array as destination.

## Main results

* `callOutFreeB`, `callOutFreeB_spec`: no call of a body with an array result writes it to a
  given array.
* `roKeepCB`: the read-only check of the image of a calling body at a slot map.
* `regionROTB`: `RegionArrKeep.regionROB` on a program whose export has no call, and
  `roKeepCB` at the parts the gate of `regionBack` computes on a program with calls.
* `roStores`, `storeIn_callImgW_ro`: the frame words and the words of the arrays outside a
  set of names, and the stores of one step of the image of a calling body that writes none of
  those arrays.
* `steps_callImgW_keep_ro`, `haltsO_of_runChain_keep_ro`: `LinkKeep.steps_callImgW_keep` and
  `LinkKeep.haltsO_of_runChain_keep` at a set that holds the stores outside the arrays of a set
  of names that the image never writes.
* `ok_foot_mem_ro`: the footprint of a callee at a call site whose array result has a
  destination outside the set of names.
* `regionBack_linked_keep_ro`: under `regionROTB`, the halting run of the linked bytes of a
  calling body also keeps every byte of each pointer region other than the region of an out
  result.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (slotOfReg)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotRen unren)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (abiReg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (isResRegion)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep (noArrWriteB regionROB)

/-- **The call clause of the read-only check**: no instruction of `B` is a shadow call to a
    symbol `f` with an array result (`ao f` is some length) whose destination is `A`. -/
def callOutFreeB (ao : String → Option Nat) (A : String) (B : List LinstrRM) : Bool :=
  B.all fun i => match LprogIsa.shadowCall? i.1 with
    | some (dst, f, _) => (ao f).isNone || dst != A
    | none => true

/-- A shadow call of a body that passes `callOutFreeB ao A` to a symbol with an array result
    has a destination other than `A`. -/
theorem callOutFreeB_spec {ao : String → Option Nat} {A : String} {B : List LinstrRM}
    (h : callOutFreeB ao A B = true) {i : LinstrRM} (hi : i ∈ B) {dst f : String} {x : _}
    (hc : LprogIsa.shadowCall? i.1 = some (dst, f, x)) {n : Nat} (hn : ao f = some n) :
    dst ≠ A := by
  have h1 := List.all_eq_true.1 h i hi
  simp only [hc, hn, Option.isNone_some, Bool.false_or, bne_iff_ne] at h1
  exact h1

/-- **The read-only check of the image of a calling body**: each array parameter `j` of `σ`
    whose region is not the region of an out result has its register, its renamed name
    `renOf ps (argName j)` names it back (`unren`) and is the slot array of the region's length
    at the slot of its register in the slot map `sl`, no instruction of the image `img` stores
    into that array, and no call of `img` with an array result has it as destination. -/
def roKeepCB (σ : AbiLayout) (nm : String → String) (ps : List (String × String))
    (sl : String → Option (String × Nat)) (ao : String → Option Nat) (img : List LinstrRM) :
    Bool :=
  (List.range σ.args.length).all fun j =>
    match σ.args[j]? with
    | some x =>
        match x.kind with
        | .words n =>
            isResRegion σ (x.reg, n)
              || (sl (slotOfReg (nm x.reg)) == some (renOf ps (argName j), n)
                && abiReg σ (argName j) == some x.reg
                && unren ps (renOf ps (argName j)) == argName j
                && img.all (noArrWriteB (renOf ps (argName j)))
                && callOutFreeB ao (renOf ps (argName j)) img)
        | .scalar => true
    | none => true

/-- **The read-only check of the back half at linked functions**: `regionROB` on a program
    whose export calls no linked function, and on a program with calls `roKeepCB` at the image
    `callImg` of the printed body, at the slot map and the pairs of the parts that the gate of
    `regionBack` computes at the table `regionCallee` finds; `false` when a stage declines. -/
def regionROTB (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData) : Bool :=
  match exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 with
  | some r0 =>
      match regionCallee linked (legalizeRegion p) r0.code with
      | some none => regionROB σ a p
      | some (some T) =>
          match regionLprogC a (legalizeRegion p) (some T) (regionWebsEx σ exportReg) with
          | some (P, cert) =>
              match firstBody (regionPrinted P) with
              | some b =>
                  let r := regionWebsAt (regionWebsEx σ exportReg) (some T) r0
                  let d := regionCoParts σ exportReg b t (calleeCodeT (some T) r.code) r.res
                    cert (some T)
                  let sl := slotRen (FrameSlotMap.slotArrR σ exportReg b) (renOf d.ps)
                  roKeepCB σ exportReg d.ps sl (calleeAOT (some T))
                    (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b)
              | none => false
          | none => false
      | none => false
  | none => false

/-! ## 1. The stores outside the read-only arrays -/

section Stores

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN (LstateN)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (accArr imgInstr virtImg physImgB)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (LprogM singletonProgM findInstrMem)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (evalInstrPMemFk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrCongr (srcNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCellsLoop
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (carryIns classifyK)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrStore
open CatCrypt.Crypto.SecureCompilation.SepLogic (Rng)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (StoreIn storeIn_lopn_iff stepWrites storeA?
  storeR?_of_ne_zero)

variable {frame : String → Option (BitVec 64)} {slotArr : String → Option (String × Nat)}
  {base : String → BitVec 64} {rsp : BitVec 64}

/-- **The stores outside the arrays of `R`**: the bytes of the frame words of `frame` and of
    the words `cellAt (base A) j`, `j < n`, of the arrays `(A, n)` of `slotArr` with `¬ R A`. -/
def roStores (frame : String → Option (BitVec 64)) (slotArr : String → Option (String × Nat))
    (base : String → BitVec 64) (R : String → Prop) : Set (BitVec 64) :=
  {x | ∃ a, ((∃ q, frame q = some a)
      ∨ ∃ q A n j, slotArr q = some (A, n) ∧ ¬ R A ∧ j < n ∧ a = cellAt (base A) j)
    ∧ x ∈ (⟨a, 8⟩ : Rng 64)}

/-- The stores outside the arrays of `R` are among the stores `imgStores`. -/
theorem roStores_subset (R : String → Prop) :
    roStores frame slotArr base R ⊆ imgStores frame slotArr base := by
  rintro x ⟨a, h | ⟨q, A, n, j, hq, -, hj, rfl⟩, hx⟩
  · exact ⟨a, .inl h, hx⟩
  · exact ⟨_, .inr ⟨q, A, n, j, hq, hj, rfl⟩, hx⟩

/-- The bytes of a frame word lie in `roStores`. -/
theorem frame_mem_roStores {R : String → Prop} {q : String} {a : BitVec 64}
    (hq : frame q = some a) : ∀ x ∈ (⟨a, 8⟩ : Rng 64), x ∈ roStores frame slotArr base R :=
  fun _ hx => ⟨a, .inl ⟨q, hq⟩, hx⟩

/-- The bytes of a word of an array outside `R` lie in `roStores`. -/
theorem cell_mem_roStores {R : String → Prop} {q A : String} {n j : Nat}
    (hq : slotArr q = some (A, n)) (hA : ¬ R A) (hj : j < n) :
    ∀ x ∈ (⟨cellAt (base A) j, 8⟩ : Rng 64), x ∈ roStores frame slotArr base R :=
  fun _ hx => ⟨_, .inr ⟨q, A, n, j, hq, hA, hj, rfl⟩, hx⟩

/-- The bytes of the `n` words of an array of length `n` outside `R` lie in `roStores`. -/
theorem arr_mem_roStores {R : String → Prop} {q A : String} {n : Nat}
    (hq : slotArr q = some (A, n)) (hA : ¬ R A) :
    ∀ x ∈ (⟨base A, 8 * n⟩ : Rng 64), x ∈ roStores frame slotArr base R := by
  intro x hx
  rw [Rng.mem_def] at hx
  refine cell_mem_roStores (j := (x - base A).toNat / 8) hq hA (by simp only at hx; omega) x ?_
  rw [Rng.mem_def]
  simp only [cellAt] at hx ⊢
  bv_omega

/-- **`StoreIn` at an instruction from its stores.** The step at the program counter of `s`
    stores in `M` when `M` holds the bytes of every frame word, of the word of an indexed
    store `STOREIDX` of the instruction, of the word of a cell store of the instruction, of the
    words an array zeroing `ZEROARR` of the instruction writes and of the word of a
    constant-index store `STOREIMM` of the instruction. -/
theorem storeIn_of_cases {M : Set (BitVec 64)} {c : Lcmd} {s : LstateA} {bi : Linstr}
    (hb : c[s.reg.lpc]? = some bi)
    (hF : ∀ q a, frame q = some a → ∀ x ∈ (⟨a, 8⟩ : Rng 64), x ∈ M)
    (hI : ∀ d o b idx sc v p vi, X86Backend.LprogAsmPrinter.untagCaret o = "STOREIDX" →
      bi.li_i = .Lopn [.reg d] o [.arrIdx b idx sc, .reg v] →
      s.reg.getW b 64 = some p → s.reg.getW idx 64 = some vi →
      ∀ x ∈ (⟨p + BitVec.ofNat 64 (sc * vi.toNat), 8⟩ : Rng 64), x ∈ M)
    (hC : ∀ b off v p, cellA? bi.li_i = some (.st b off v) → s.reg.getW b 64 = some p →
      ∀ x ∈ (⟨p + BitVec.ofNat 64 off, 8⟩ : Rng 64), x ∈ M)
    (hZ : ∀ b n w p, (∃ o, X86Backend.LprogAsmPrinter.untagCaret o = "ZEROARR"
        ∧ bi.li_i = .Lopn [] o [.reg b, .imm n, .imm w]) →
      s.reg.getW b 64 = some p → ∀ x ∈ (⟨p, 8 * n⟩ : Rng 64), x ∈ M)
    (hS : ∀ d b v k p, (∃ o, X86Backend.LprogAsmPrinter.untagCaret o = "STOREIMM"
        ∧ bi.li_i = .Lopn [.reg d] o [.reg b, .reg v, .imm k]) →
      s.reg.getW b 64 = some p → ∀ x ∈ (⟨p + BitVec.ofNat 64 (8 * k), 8⟩ : Rng 64), x ∈ M) :
    StoreIn M frame c s := by
  obtain ⟨ii, li⟩ := bi
  cases li with
  | Lopn ds o ss =>
    rw [storeIn_lopn_iff hb]
    intro R hR x hx
    by_cases hzt : ∃ w n, tagAt c s.reg.lpc (.Lopn ds o ss) = .zero w n
    · obtain ⟨w, n, ht⟩ := hzt
      rw [ht] at hR
      unfold SepLogic.Addr.storeR? at hR
      simp only at hR
      split_ifs at hR
      split at hR
      · rename_i b hza
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hR
        have ho : X86Backend.LprogAsmPrinter.untagCaret o = "ZEROARR" := by
          by_contra hne
          simp only [tagAt, tagA, ite_eq_right hne, storeImmTagA] at ht
          split_ifs at ht
          split at ht <;> cases ht
        have hshape : ds = [] ∧ ∃ n' w', ss = [.reg b, .imm n', .imm w'] := by
          rw [X86Backend.NarrowTyping.normA_of_untagCaret ho (by decide)] at hza
          unfold zeroArrA? at hza
          split at hza
          · rename_i heq
            simp only [LinstrR.Lopn.injEq] at heq
            obtain ⟨rfl, rfl, rfl⟩ := heq
            split_ifs at hza
            cases hza
            exact ⟨rfl, _, _, rfl⟩
          · cases hza
        obtain ⟨rfl, n', w', rfl⟩ := hshape
        rw [tagAt_of_ne (by simp [JasminLsemCast.movImmStruct?])] at ht
        simp only [tagA, ho, zeroTagA] at ht
        simp at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact hZ _ _ _ p ⟨o, ho, rfl⟩ hp x hx
      · cases hR
    have hz : ∀ w n, tagAt c s.reg.lpc (.Lopn ds o ss) ≠ .zero w n :=
      fun w n h => hzt ⟨w, n, h⟩
    rw [storeR?_of_ne_zero (i := (normA (.Lopn ds o ss), tagAt c s.reg.lpc (.Lopn ds o ss)))
      hz] at hR
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hR
    rcases storeA?_cases ha with ⟨q, hq⟩ | ⟨b, idx, sc, v, p, vi, hs, hp, hvi, rfl⟩
      | ⟨b, off, v, p, hcl, hp, rfl⟩ | ⟨n, d, b, v, k, p, ht, hst, hp, hia⟩
    · exact hF q a hq x hx
    · rw [storeIdxA?_normA_eq] at hs
      unfold storeIdxA? at hs
      split at hs
      · split_ifs at hs with ho
        rename_i he
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        exact hI _ _ _ _ _ _ p vi ho he hp hvi x hx
      · cases hs
    · rw [cellA?_normA_eq] at hcl
      exact hC b off v p hcl hp x hx
    · by_cases hso : X86Backend.LprogAsmPrinter.untagCaret o = "STOREIMM"
      · rw [X86Backend.NarrowTyping.normA_of_untagCaret hso (by decide)] at hst
        unfold storeImmStruct? at hst
        split at hst
        · rename_i heq
          simp only [LinstrR.Lopn.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
          rw [tagAt_of_ne (by simp [JasminLsemCast.movImmStruct?])] at ht
          simp [tagA, hso, storeImmTagA] at ht
          subst ht
          rw [storeImmAddr?_of_lt p (Nat.lt_succ_self _)] at hia
          cases hia
          exact hS _ _ _ _ p ⟨o, hso, rfl⟩ hp x hx
        · cases hst
      · exact absurd ht (tagAt_ne_storeImm _ _ hso _ _)
  | _ => simp [StoreIn, stepWrites, hb]

/-- **The indexed store of an image step with carry chains, with its array**: under
    `ImgRelW` and the positionwise gate `ImgGateW` outside its exempt set, a `STOREIDX`
    through the base register `b` has scale `8`, `b` holds the pointer of an array `A`, and
    the stored word is a word of `A`, so it lies in `roStores` for every `R` without `A`. -/
theorem idxSt_arr_of_imgStepWG {c : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    {X : Nat → Prop} (hG : ImgGateW frame slotArr c X) (P : LprogM) {s t : LstateMF}
    {sa : LstateA} {zf : Bool} (hrel : ImgRelW frame slotArr base c s sa zf) {bi : Linstr}
    (hb : c[sa.reg.lpc]? = some bi) (hlt : sa.reg.lpc < c.length - 1) (hX : ¬ X sa.reg.lpc)
    (hstep : evalInstrPMemFk true P (imgInstr slotArr c sa.reg.lpc bi.li_i) s = some t)
    {d o b idx v : String} {sc : Nat} {p vi : BitVec 64}
    (ho : X86Backend.LprogAsmPrinter.untagCaret o = "STOREIDX")
    (hx : bi.li_i = .Lopn [.reg d] o [.arrIdx b idx sc, .reg v])
    (hp : sa.reg.getW b 64 = some p) (hvi : sa.reg.getW idx 64 = some vi) :
    ∃ A n, accArr slotArr c sa.reg.lpc b = some (A, n) ∧ sc = 8
      ∧ ∀ R : String → Prop, ¬ R A →
        ∀ x ∈ (⟨p + BitVec.ofNat 64 (sc * vi.toNat), 8⟩ : Rng 64),
          x ∈ roStores frame slotArr base R := by
  have hg : instrGateBW frame slotArr c sa.reg.lpc bi.li_i = true :=
    hG.instr _ _ hb (by omega) hX
  simp only [instrGateBW, gateAtW, Bool.and_eq_true] at hg
  obtain ⟨⟨-, hrd0⟩, hg⟩ := hg
  have hxo : (∃ d o v, X86Backend.LprogAsmPrinter.untagCaret o = "STOREIDX"
        ∧ bi.li_i = .Lopn [.reg d] o [.arrIdx b idx sc, .reg v])
      ∨ ∃ d o, X86Backend.LprogAsmPrinter.untagCaret o = "LOADIDX"
        ∧ bi.li_i = .Lopn [.reg d] o [.arrIdx b idx sc] := .inl ⟨d, o, v, ho, hx⟩
  have hkc : classifyK bi.li_i = none := by rw [hx]; simp [classifyK]
  have hci : carryI? bi.li_i = none := by rw [hx]; simp [carryI?]
  have hcI : idx ∉ carryIns bi.li_i := by rw [hx]; simp [carryIns]
  have hiR : idx ∈ readNames bi.li_i := by rw [hx]; simp [readNames, srcNames]
  rw [hci] at hg
  by_cases hsc : sc = 8
  swap
  · rw [icase_idx_ne hsc hxo] at hg
    simp [castGateB, hkc] at hg
  subst hsc
  have hcp : copyInB frame c (oneBitAt frame c sa.reg.lpc) bi.li_i = false := by
    rw [hx]; simp [copyInB, slotMov?]
  have hrd : readOkB (gateReadSet frame (oneBitAt frame c sa.reg.lpc) bi.li_i) bi.li_i
      = true := by
    simpa [castReadB, hkc, hcp] using hrd0
  have hc : icase frame bi.li_i = .stx d b idx v := by rw [hx]; simp [icase, ho]
  simp only [hc, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Option.isSome_iff_exists] at hg
  obtain ⟨⟨⟨⟨⟨A, n⟩, hacc⟩, hidx⟩, hbf⟩, -⟩ := hg
  simp only [gateReadSet, hc] at hrd
  have hidxW : idx ∉ oneBitAt frame c sa.reg.lpc := readOkB_spec hrd hiR hcI
  obtain ⟨q, hq, hpb⟩ := ImgGateW.ptr_of_reloadW hsep hG hrel hacc hbf
  rw [hp] at hpb
  cases hpb
  rw [hx, imgInstr_stx_of_untagCaret slotArr c _ hacc ho] at hstep
  have hidxe := getW_congr (r := s.prog.base.reg) (r' := sa.reg) (hrel.regsEq hidx hidxW) 64
  exact ⟨A, n, hacc, rfl, fun R hA => cell_mem_roStores hq hA (idx_lt_of_checked hstep
    (.inl ⟨_, A, A, v, rfl, by simp [storeStruct?]⟩) (hidxe.trans hvi))⟩

/-- **The zeroing of an image step with carry chains, with its array**: the zeroed words are
    the words of the array `A` whose pointer the base register holds, so they lie in
    `roStores` for every `R` without `A`. -/
theorem zarr_arr_of_imgStepWG {c : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    {X : Nat → Prop} (hG : ImgGateW frame slotArr c X) {s : LstateMF} {sa : LstateA}
    {zf : Bool} (hrel : ImgRelW frame slotArr base c s sa zf) {bi : Linstr}
    (hb : c[sa.reg.lpc]? = some bi) (hlt : sa.reg.lpc < c.length - 1) (hX : ¬ X sa.reg.lpc)
    {b : String} {n w : Nat} {p : BitVec 64}
    (hx : ∃ o, X86Backend.LprogAsmPrinter.untagCaret o = "ZEROARR"
      ∧ bi.li_i = .Lopn [] o [.reg b, .imm n, .imm w])
    (hp : sa.reg.getW b 64 = some p) :
    ∃ A, accArr slotArr c sa.reg.lpc b = some (A, n)
      ∧ ∀ R : String → Prop, ¬ R A →
        ∀ x ∈ (⟨p, 8 * n⟩ : Rng 64), x ∈ roStores frame slotArr base R := by
  have hg : instrGateBW frame slotArr c sa.reg.lpc bi.li_i = true :=
    hG.instr _ _ hb (by omega) hX
  obtain ⟨o, ho, hx⟩ := hx
  simp only [instrGateBW, gateAtW, Bool.and_eq_true] at hg
  obtain ⟨-, hg⟩ := hg
  have hci : carryI? bi.li_i = none := by rw [hx]; simp [carryI?]
  have hc : icase frame bi.li_i = .zarr b n w := by rw [hx]; simp [icase, castTagW, ho]
  rw [hci, hc] at hg
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
  obtain ⟨⟨hm, -⟩, hbf⟩ := hg
  cases hacc : accArr slotArr c sa.reg.lpc b with
  | none => rw [hacc] at hm; cases hm
  | some An =>
    obtain ⟨A, m⟩ := An
    rw [hacc] at hm
    obtain rfl : n = m := by simpa using hm
    obtain ⟨q, hq, hpb⟩ := ImgGateW.ptr_of_reloadW hsep hG hrel hacc hbf
    rw [hp] at hpb
    cases hpb
    exact ⟨A, rfl, fun R hA => arr_mem_roStores hq hA⟩

/-- **The constant-index store of an image step with carry chains, with its array**: the
    stored word is a word of the array `A` whose pointer the base register holds, so it lies
    in `roStores` for every `R` without `A`. -/
theorem simm_arr_of_imgStepWG {c : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    {X : Nat → Prop} (hG : ImgGateW frame slotArr c X) {s : LstateMF} {sa : LstateA}
    {zf : Bool} (hrel : ImgRelW frame slotArr base c s sa zf) {bi : Linstr}
    (hb : c[sa.reg.lpc]? = some bi) (hlt : sa.reg.lpc < c.length - 1) (hX : ¬ X sa.reg.lpc)
    {d b v : String} {k : Nat} {p : BitVec 64}
    (hx : ∃ o, X86Backend.LprogAsmPrinter.untagCaret o = "STOREIMM"
      ∧ bi.li_i = .Lopn [.reg d] o [.reg b, .reg v, .imm k])
    (hp : sa.reg.getW b 64 = some p) :
    ∃ A m, accArr slotArr c sa.reg.lpc b = some (A, m)
      ∧ ∀ R : String → Prop, ¬ R A →
        ∀ x ∈ (⟨p + BitVec.ofNat 64 (8 * k), 8⟩ : Rng 64), x ∈ roStores frame slotArr base R := by
  have hg : instrGateBW frame slotArr c sa.reg.lpc bi.li_i = true :=
    hG.instr _ _ hb (by omega) hX
  obtain ⟨o, ho, hx⟩ := hx
  simp only [instrGateBW, gateAtW, Bool.and_eq_true] at hg
  obtain ⟨-, hg⟩ := hg
  have hci : carryI? bi.li_i = none := by rw [hx]; simp [carryI?]
  have hc : icase frame bi.li_i = .simm d b v k := by rw [hx]; simp [icase, castTagW, ho]
  rw [hci, hc] at hg
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
  obtain ⟨⟨hm, hbf⟩, -⟩ := hg
  cases hacc : accArr slotArr c sa.reg.lpc b with
  | none => rw [hacc] at hm; cases hm
  | some An =>
    obtain ⟨A, m⟩ := An
    rw [hacc] at hm
    have hk : k < m := by simpa using hm
    obtain ⟨q, hq, hpb⟩ := ImgGateW.ptr_of_reloadW hsep hG hrel hacc hbf
    rw [hp] at hpb
    cases hpb
    exact ⟨A, m, rfl, fun R hA => cell_mem_roStores hq hA hk⟩

end Stores

/-! ## 2. The steps of a segment and a chain of segments and calls -/

section Chain

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport hiding regName
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun (stepA)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (evalInstrPMemFk)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut (RunChain Glue)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (Steps Halted atPc)
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (FinLea)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted
  (gpOk phys gpFacts evalInstrA_leaFrame)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (ACorr redW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW
  (ACorrW widenS NarrowInv narrowInv_step)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimWCond
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind CallAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe
  (retWord entryOf entryOf_regs entryOf_mem retOps_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
  (CalleeRun CalleeSig CalleeSpec HaltsO InFrame)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (StoreIn)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState InRange8)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep (keep_of_stepA cellSt_of_gateAtW)

variable {frame : String → Option (BitVec 64)} {slotArr : String → Option (String × Nat)}
  {base : String → BitVec 64} {rsp : BitVec 64} {body : Lcmd}

/-- **The stores of one step of the image of a calling body, off the calls, outside the arrays
    of `R`**: `LinkKeep.storeIn_callImgW` with the stores in `roStores`, when the image of the
    instruction writes no array of a name of `R`. -/
theorem storeIn_callImgW_ro (hsep : ImgSep frame slotArr base rsp)
    (hgate : imgGateCBW frame slotArr body = true) (P : LprogM) {s t : LstateMF} {sa : LstateA}
    {zf : Bool} (hrel : ImgRelW frame slotArr base body s sa zf)
    (hinv : CidxInv slotArr base body s) {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi)
    (hlt : sa.reg.lpc < body.length - 1) (hnc : ∀ ra tg, bi.li_i ≠ .Lcall ra tg)
    (hstep : evalInstrPMemFk true P (imgInstr slotArr body sa.reg.lpc bi.li_i) s = some t)
    {R : String → Prop}
    (hnw : ∀ A, R A → noArrWriteB A (imgInstr slotArr body sa.reg.lpc bi.li_i) = true) :
    StoreIn (roStores frame slotArr base R) frame body sa := by
  have hG := imgGateW_of_imgGateCBW hgate
  by_cases hX : exemptCW frame slotArr body sa.reg.lpc
  · simp only [exemptCW, hb, Option.any_some, Bool.or_eq_true] at hX
    rcases hX with hr | harm
    · cases hx : bi.li_i with
      | Lcall ra t => exact absurd hx (hnc ra t)
      | _ => rw [hx] at hr; simp [remoteCallB] at hr
    simp only [cidxArmCW, Bool.and_eq_true] at harm
    obtain ⟨A, n, idx, v, -, -, hst, -⟩ := cidxArmB_spec harm.1
    have hnR : ¬ R A := fun hRA => by
      have h1 := hnw A hRA
      rw [imgInstr_cellIdxStore slotArr hst] at h1
      cases idx <;> simp [noArrWriteB, cellStoreImg, storeStruct?, zeroStruct?,
        storeImmStruct?] at h1
    have he := hstep
    rw [imgInstr_cellIdxStore slotArr hst] at he
    obtain ⟨c, D, w, hx, hcp, hw, -, hD⟩ := cidxStore_addr P hrel hinv hb harm.1 hst he
    have hcl : cellA? bi.li_i = some (.st D 0 v) := by
      rw [hx]
      simp [cellA?, hcp, LprogAsmPrinter.untagCaret_of_caret_free
        (by decide : '^' ∉ "MOV:64".toList)]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hac, _⟩ :=
      cellIdxStore?_spec hst
    obtain ⟨q, -, hq, -⟩ := ImageAddrSim.accArr_spec hac
    refine storeIn_of_cases hb (fun q a hq => frame_mem_roStores hq)
      (fun d o b i sc v' p vi ho h _ _ => ?_) (fun b off v' p h hp => ?_)
      (fun b n' w p h _ => ?_) (fun d b u j p h _ => ?_)
    · rw [hx] at h
      simp at h
    · rw [hcl] at h
      cases h
      rw [hD] at hp
      cases hp
      simpa [cellAt] using cell_mem_roStores (frame := frame) (base := base) hq hnR hw
    · obtain ⟨_, -, h⟩ := h
      rw [hx] at h
      simp at h
    · obtain ⟨_, -, h⟩ := h
      rw [hx] at h
      simp at h
  · have hg := hG.instr _ _ hb (by omega) hX
    refine storeIn_of_cases hb (fun q a hq => frame_mem_roStores hq)
      (fun d o b i sc v p vi ho hx hp hvi => ?_) (fun b off v p h hp => ?_)
      (fun b n' w p h hp => ?_) (fun d b u j p h hp => ?_)
    · obtain ⟨A, n, hacc, hsc, hmem⟩ :=
        idxSt_arr_of_imgStepWG hsep hG P hrel hb hlt hX hstep ho hx hp hvi
      subst hsc
      refine hmem R (fun hRA => ?_)
      have h1 := hnw A hRA
      rw [hx, imgInstr_stx_of_untagCaret slotArr body _ hacc ho] at h1
      simp [noArrWriteB, storeStruct?, zeroStruct?, storeImmStruct?] at h1
    · exact absurd h (cellSt_of_gateAtW hg b off v)
    · obtain ⟨A, hacc, hmem⟩ := zarr_arr_of_imgStepWG hsep hG hrel hb hlt hX h hp
      refine hmem R (fun hRA => ?_)
      have h1 := hnw A hRA
      obtain ⟨o, ho, hx⟩ := h
      rw [hx, imgInstr_zeroArr_of_untagCaret slotArr body _ hacc ho] at h1
      simp [noArrWriteB, storeStruct?, zeroStruct?, storeImmStruct?] at h1
    · obtain ⟨A, m, hacc, hmem⟩ := simm_arr_of_imgStepWG hsep hG hrel hb hlt hX h hp
      refine hmem R (fun hRA => ?_)
      have h1 := hnw A hRA
      obtain ⟨o, ho, hx⟩ := h
      rw [hx, imgInstr_storeImm_of_untagCaret slotArr body _ hacc ho] at h1
      simp [noArrWriteB, storeStruct?, zeroStruct?, storeImmStruct?] at h1

/-- **The footprint of a callee at a call site, outside the arrays of `R`**:
    `LinkKeep.ok_foot_mem` at a set that holds `roStores`, when a callee with an array result
    has a destination outside `R`. -/
theorem ok_foot_mem_ro {k : CalleeKind} {site : Nat → String × List String} {f : String}
    {G : Nat} (hk : k.Ok frame slotArr base rsp body site f G) {R : String → Prop}
    {M : Set (BitVec 64)} (hM : roStores frame slotArr base R ⊆ M)
    (hG : ∀ x, InFrame (rsp + BitVec.ofInt 64 (-8)) G x → x ∈ M)
    {s : LstateMF} {sa : LstateA} {zf : Bool} {sA : AState}
    (hrel : ImgRel frame slotArr base body s sa zf) (hc : ACorr rsp sA sa)
    (hcall : CallAt body f sa.reg.lpc) (hdst : k.isOut = true → ¬ R (site sa.reg.lpc).1)
    (ret : Nat) (x : BitVec 64) (hx : k.sig.foot (entryOf ret sA) x) : x ∈ M := by
  have he : (entryOf ret sA).regs "%rsp" = rsp + BitVec.ofInt 64 (-8) := by
    rw [entryOf_regs, ite_eq_left rfl, retWord, hc.sp]
  have hout : ∀ {F n : Nat} {po q A : String}, F ≤ G → gpOk po = true →
      sa.reg.getW po 64 = some (base A) → slotArr q = some (A, n) → ¬ R A →
      (InFrame ((entryOf ret sA).regs "%rsp") F x
        ∨ ∃ j < n, InRange8 (cellAt ((entryOf ret sA).regs (phys po)) j) x) → x ∈ M := by
    intro F n po q A hF hgp hptr hq hnR h
    rcases h with h | ⟨j, hj, h⟩
    · exact hG x (he ▸ inFrame_mono_of_le hF h)
    · rw [entryOf_regs, ite_eq_right (gpFacts hgp).physNe,
        Option.some.inj ((hc.regs po hgp).symm.trans hptr)] at h
      exact hM (cell_mem_roStores hq hnR hj x h)
  cases k with
  | word c res pr room =>
    obtain ⟨-, hF, -, -⟩ := hk
    exact hG x (he ▸ hF _ x hx)
  | outO l ps po n =>
    obtain ⟨hL, hle, -, hentry, hqA⟩ := hk
    obtain ⟨q, hq⟩ := hqA _ hcall
    exact hout hle hL.po_gp (hentry s sa zf sA hrel hc hcall).1 hq (hdst rfl)
      (LinkedFnCallee.footBelowOut_outSig hL _ x hx)
  | ins l ps res =>
    obtain ⟨hL, -, -, hle, -, -⟩ := hk
    exact hG x (he ▸ inFrame_mono_of_le hle
      (LinkedFnContract.footBelow_contractSig hL.result _ _ _ x hx))
  | outC l ps po n =>
    obtain ⟨hL, -, -, hle, hqA, hA, hpar, -⟩ := hk
    obtain ⟨q, hq⟩ := hqA _ hcall
    exact hout hle hL.po_gp
      ((List.forall₂_iff_zip.1 (hpar s sa zf sA hrel hc hcall)).2 (hA _ hcall)).2.2 hq (hdst rfl)
      (LinkedFnContract.footBelowOut_contractSig hL _ _ _ x hx)

/-- **The steps of a segment keep the bytes outside `M`**: `LinkKeep.steps_callImgW_keep` at a
    set `M` that holds the red-zone word and the stores `roStores` outside the arrays of `R`,
    when no instruction of the image writes an array of a name of `R`. -/
theorem steps_callImgW_keep_ro (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {O : Nat → AState → AState → Prop} {prog : List RInstr} {pos : Nat → Nat}
    {tgt : String → Nat} {FinA : LstateA → AState → Prop}
    (hbytes : ByteSegW frame rsp body O prog pos tgt FinA)
    {M : Set (BitVec 64)} (hred : ∀ x, InRange8 (redW rsp) x → x ∈ M) {R : String → Prop}
    (hM : roStores frame slotArr base R ⊆ M)
    {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (site : Nat → String × List String) (fn : String)
    (hnw : ∀ A, R A → (callImg slotArr site body).all (noArrWriteB A) = true) :
    ∀ (n : Nat) (s u : LstateMF) (sa : LstateA) (zf : Bool) (sA : AState),
      SegStW frame slotArr base rsp body fn s sa zf sA →
      Steps I (singletonProgM fn (callImg slotArr site body)) n s u →
      ∃ sa' zf' sA', SegStW frame slotArr base rsp body fn u sa' zf' sA'
        ∧ (∀ x, x ∉ M → sA'.mem x = sA.mem x)
        ∧ ∀ s'', HaltsO aMachine O prog (pos sa'.reg.lpc) sA' s'' →
            HaltsO aMachine O prog (pos sa.reg.lpc) sA s''
  | 0, s, u, sa, zf, sA, hst, h => by
      have hsu : s = u := Option.some.inj h
      subst hsu
      exact ⟨sa, zf, sA, hst, fun _ _ => rfl, fun _ hr => hr⟩
  | n + 1, s, u, sa, zf, sA, hst, h => by
      simp only [Steps, Ascent.CutPoint.iter, Option.bind_eq_some_iff] at h
      obtain ⟨c, hc, h⟩ := h
      unfold LprogIsa.Isa.lsemStepPMemF at hc
      cases hf : findInstrMem (singletonProgM fn (callImg slotArr site body)) s.prog with
      | none => rw [hf] at hc; cases hc
      | some i =>
        rw [hf] at hc
        dsimp only at hc
        have hck := hI _ _ _ _ hc
        have hrel := hst.rel
        have hz := hrel.zf
        subst hz
        rw [X86Backend.OwnedLprogTV.findInstrMem_single hst.lfn, ← hrel.pc] at hf
        have hlt : sa.reg.lpc < body.length - 1 := by
          have := (List.getElem?_eq_some_iff.mp hf).1
          rwa [callImg_length] at this
        have hnwi : ∀ A, R A → noArrWriteB A i = true := fun A hA => by
          have hmem := List.mem_of_getElem? hf
          have := hnw A hA
          rw [List.all_eq_true] at this
          exact this i hmem
        obtain ⟨bi, hb⟩ : ∃ bi, body[sa.reg.lpc]? = some bi :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hnc : ∀ ra tg, bi.li_i ≠ .Lcall ra tg := by
          intro ra tg e
          obtain rfl := callSitesB_call hsites hb hlt e
          obtain ⟨f, l⟩ := tg
          rw [callImg_getElem?_call slotArr site hb (by omega) e] at hf
          obtain rfl := Option.some.inj hf
          have hn := LprogIsaProcs.evalInstrPMemF_shadowCall
            (singletonProgM fn (callImg slotArr site body))
            (LprogIsa.callShadow (site sa.reg.lpc).1 f
              ((site sa.reg.lpc).2.map LOperand.reg), .reg none) s
            (by rw [LprogIsa.shadowCall?_callShadow]; exact Option.some_ne_none _)
          rw [JasminLsemMemChecked.evalInstrPMemF_of_k hck] at hn
          cases hn
        rw [callImg_getElem?_of_ne slotArr site hb (fun f l => hnc none (f, l)),
          virtImg_getElem?, List.getElem?_dropLast, ite_eq_left hlt, hb, Option.map_some] at hf
        obtain rfl := Option.some.inj hf
        have hfn1 : c.prog.lfn = fn :=
          (X86Backend.AllocCheck.LcmdCFG.evalInstrPMemF_next _ _ s c
            (JasminLsemMemChecked.evalInstrPMemF_of_k hck)).1.trans hst.lfn
        obtain ⟨-, hsl, sa1, hst1, hcase⟩ :=
          stepOut_callImgW hsep hphys hgate site fn hrel hst.inv hb hlt hnc hck
        obtain ⟨hw, hcs⟩ := safeAt_of_imgGateCBW (rsp := rsp) hgate hrel hb hlt hnc
        have hn1 : NarrowInv body sa1 := narrowInv_step hst.narrow hst1
        obtain ⟨sA1, hA1, -, hz1, hcy1, hk1⟩ :=
          hbytes.step sa s.zf sa1 c.zf sA ⟨hsl, hw, hcs, hst.narrow⟩ hst1 hst.corr hst.cond
            hst.carry
        have hm1 := keep_of_stepA hred hM
          (storeIn_callImgW_ro hsep hgate _ hrel hst.inv hb hlt hnc hck hnwi) hst1 hst.corr hA1
        rcases hcase with ⟨hrel1, hinv1⟩
          | ⟨⟨bp, ii, l, hbp, hlb⟩, -, hsl1, sa2, hst2, hrel2, hinv2⟩
        · obtain ⟨sa', zf', sA', hst', hm, hk⟩ :=
            steps_callImgW_keep_ro hsep hphys hgate hsites hbytes hred hM hI site fn hnw n c u sa1
              c.zf sA1 ⟨hfn1, hrel1, hinv1, hA1, hz1, hcy1, hn1⟩ h
          exact ⟨sa', zf', sA', hst', fun x hx => (hm x hx).trans (hm1 x hx),
            fun s'' hr => hk1 _ (hk _ hr)⟩
        · obtain ⟨hw1, hcs1⟩ := safeAt_label (rsp := rsp) hbp hlb
          obtain ⟨sA2, hA2, -, hz2, hcy2, hk2⟩ :=
            hbytes.step sa1 c.zf sa2 c.zf sA1 ⟨hsl1, hw1, hcs1, hn1⟩ hst2 hA1 hz1 hcy1
          have hm2 := keep_of_stepA hred hM
            (ImageAddrStore.accessIn_of_label hbp hlb).1 hst2 hA1 hA2
          obtain ⟨sa', zf', sA', hst', hm, hk⟩ :=
            steps_callImgW_keep_ro hsep hphys hgate hsites hbytes hred hM hI site fn hnw n c u sa2
              c.zf sA2 ⟨hfn1, hrel2, hinv2, hA2, hz2, hcy2, narrowInv_step hn1 hst2⟩ h
          exact ⟨sa', zf', sA', hst',
            fun x hx => ((hm x hx).trans (hm2 x hx)).trans (hm1 x hx),
            fun s'' hr => hk1 _ (hk2 _ (hk _ hr))⟩

/-- **A chain of segments and calls keeps the bytes outside `M`**:
    `LinkKeep.haltsO_of_runChain_keep` at a set `M` that holds the red-zone word, the return
    word, the footprints of the callees and the stores `roStores` outside the arrays of `R`,
    when no instruction of the image writes an array of a name of `R`. -/
theorem haltsO_of_runChain_keep_ro (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    (hcarry : ∀ k, k < body.length → X86Backend.DecodePrintedAddrW.carryPrevB body k = true)
    {X : String → CalleeRun} {c : String → CalleeSig}
    (hX : ∀ f, CalledIn body f → CalleeSpec (X f) (c f))
    {prog : List RInstr} {pos : Nat → Nat} {tgt : String → Nat}
    {O : Nat → AState → AState → Prop}
    (hCall : ∀ f, CalledIn body f → ∀ s tr s', X f s tr s' → O (tgt f) s s') {D : DeadTab}
    (hbits : bitsDeadB frame D body = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {site : Nat → String × List String} {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body))) {F : Nat}
    (hbytes : ByteSegW frame rsp body O prog pos tgt (FinLea rsp F))
    (hStep : ∀ p u v, Glue T (singletonProgM fn (callImg slotArr site body)) p u v →
      u.prog.base.reg.lpc = p → ∀ bi ra f l, body[p]? = some bi → bi.li_i = .Lcall ra (f, l) →
      SiteStep frame slotArr base rsp body (X f) (c f) (D.dead p) (D.dead (p + 1)) u v)
    {M : Set (BitVec 64)} (hred : ∀ x, InRange8 (redW rsp) x → x ∈ M)
    (hret : ∀ x, InRange8 (rsp + BitVec.ofInt 64 (-8)) x → x ∈ M) {R : String → Prop}
    (hM : roStores frame slotArr base R ⊆ M)
    (hnw : ∀ A, R A → (callImg slotArr site body).all (noArrWriteB A) = true)
    (hfoot : ∀ f, CalledIn body f → ∀ s sa zf sA, ImgRel frame slotArr base body s sa zf →
      ACorr rsp sA sa → CallAt body f sa.reg.lpc → ∀ ret x,
      (c f).foot (entryOf ret sA) x → x ∈ M)
    {s t : LstateMF}
    (hch : RunChain I T (singletonProgM fn (callImg slotArr site body)) s t) :
    ∀ sa sA, s.prog.lfn = fn → sa.reg.lpc < body.length →
      liveW D slotArr body sa.reg.lpc = false →
      ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa → ACorr rsp sA sa →
      ∃ sA', HaltsO aMachine O prog (pos sa.reg.lpc) sA sA'
        ∧ sA'.regs "%rsp" = rsp + BitVec.ofInt 64 (Int.ofNat F)
        ∧ ∀ x, x ∉ M → sA'.mem x = sA.mem x := by
  have hSeg := segExactW_callImg hsep hphys hgate hsites hcond hbytes hI site T fn
  induction hch with
  | @done s t hseg =>
    intro sa sA hfn hlen hL hI0 hA
    obtain ⟨s', zf, hag, hrel⟩ := deadAgree_of_imgRelF (liveW_false_spec hL).1 hI0
    obtain ⟨n, hn, hhalt0⟩ := hseg
    obtain ⟨t', hn', hagt⟩ := hD n s s' t hag hn
    have hfn' : s'.prog.lfn = fn := hag.off.fn.symm.trans hfn
    have hhalt' : Halted (singletonProgM fn (callImg slotArr site body)) t' := by
      unfold Halted findInstrMem at hhalt0 ⊢
      rw [← hagt.off.fn]
      exact (congrArg (fun q => if t.prog.lfn = fn then (callImg slotArr site body)[q]? else none)
        hagt.off.pc.symm).trans hhalt0
    obtain ⟨sa', zf', sA', hst', hm, hk⟩ :=
      steps_callImgW_keep_ro hsep hphys hgate hsites hbytes
      hred hM hI site fn hnw n s' t' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn'
    obtain ⟨saE, zfE, sAE, hrelE, -, hendE, -⟩ :=
      hSeg.toEnd s' sa zf sA t' hfn' hlen hL hrel hA ⟨n, hn', hhalt'⟩
    have hend : sa'.reg.lpc + 1 = body.length := by
      rw [hst'.rel.pc, ← hrelE.pc]
      exact hendE
    have hpe : sa'.reg.lpc = body.length - 1 := by omega
    obtain ⟨-, hA2⟩ := imgRelF_of_imgRelW
      (E := D.dead (body.length - 1)) hst'.rel hst'.corr (by rw [hpe]; exact bitsDeadB_last hbits)
    obtain ⟨sA'', hrun, sB, hB, rfl⟩ := hbytes.halt (widenS sA' sa') sA' hend hA2
    refine ⟨_, hk _ hrun, ?_, fun x hx => ?_⟩
    · rw [(evalInstrA_leaFrame sB _).1, ite_eq_left rfl, hB.sp]
    · rw [(evalInstrA_leaFrame sB _).2]
      have hr : ¬ InRange8 (redW rsp) x := fun h => hx (hred x h)
      exact (hB.mem x hr).symm.trans ((hA2.mem x hr).trans (hm x hx))
  | @call s u v t p hseg hcall _ ih =>
    intro sa sA hfn hlen hL hI0 hA
    obtain ⟨s', zf, hag, hrel⟩ := deadAgree_of_imgRelF (liveW_false_spec hL).1 hI0
    obtain ⟨n, hn, hat, i, hi, hproc⟩ := hseg
    obtain ⟨u', hn', hagu⟩ := hD n s s' u hag hn
    have hfn' : s'.prog.lfn = fn := hag.off.fn.symm.trans hfn
    have hat' : atPc (singletonProgM fn (callImg slotArr site body)) p u' :=
      ⟨hagu.off.fn.symm.trans hat.1, hagu.off.pc.symm.trans hat.2⟩
    obtain ⟨sa', zf', sA', hst', hm, hk⟩ :=
      steps_callImgW_keep_ro hsep hphys hgate hsites hbytes
      hred hM hI site fn hnw n s' u' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn'
    obtain ⟨-, -, -, -, -, ⟨bi, ra, ⟨f, l⟩, hb, hbi, hprog⟩, -⟩ :=
      hSeg.toCall s' sa zf sA p u' hfn' hlen hL hrel hA ⟨n, hn', hat', i, hi, hproc⟩
    have hpu : u.prog.base.reg.lpc = p := hat.2
    have hpa : sa'.reg.lpc = p := hst'.rel.pc.trans (hagu.off.pc.symm.trans hpu)
    obtain ⟨⟨u'', zf'', hag2, hrel2⟩, hA2⟩ := imgRelF_of_imgRelW (E := D.dead p) hst'.rel
      hst'.corr (by rw [hpa]; exact bitsDeadB_call hbits hb hbi)
    have hI1 : ImgRelF frame slotArr base body (D.dead p) u (widenS sA' sa') := by
      refine ⟨u'', zf'', ?_, hrel2⟩
      have := hagu.off
      rw [hpu] at this
      exact (this.trans hag2).mono fun r hr => by simpa using hr
    have hst := hStep _ _ _ hcall hpu bi ra f l hb hbi
    have hfv : v.prog.lfn = fn := by
      obtain ⟨dst, x, rfl, -⟩ := hst
      exact (LprogIsa.lfn_retRes dst x u).trans hat.1
    have hin : CalledIn body f := ⟨p, bi, ra, l, hb, hbi⟩
    subst hpa
    obtain ⟨sA2, sa2, hpc2, hc2, hI2, hm2, hcont⟩ :=
      LinkKeep.haltsO_call_keep (hX f hin) hI1 hst hA2 ⟨bi, ra, (f, l), hb, hbi⟩ hprog (hCall f hin)
        (M := M) (fun x hx => hret x (by rwa [retWord, hA2.sp] at hx))
        (fun u' zf hr => hfoot f hin u' _ zf _ hr hA2 ⟨bi, ra, l, hb, hbi⟩)
    have hpc2' : sa2.reg.lpc = sa'.reg.lpc + 1 := hpc2
    obtain ⟨sAF, hrun, hspF, hmF⟩ := ih sa2 sA2 hfv
      (by rw [hpc2']; exact lt_of_call_imgGateCBW hgate _ _ _ _ hb hbi)
      (by rw [hpc2']; exact liveW_succ_call hflags hcarry hb hbi)
      (by rw [hpc2']; exact hI2) hc2
    rw [hpc2', hbytes.pos_call _ bi ra _ hb hbi] at hrun
    exact ⟨sAF, hk _ (hcont _ hrun), hspF,
      fun x hx => ((hmF x hx).trans (hm2 x hx)).trans (hm x hx)⟩

end Chain

/-! ## 3. The linked bytes of a calling body -/

section Back

open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (ProcTable)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (runOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (HaltsC)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs regionWords)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep (regionBack_linked_setup
  callStack_mem_layoutMem)

/-- A read-only region of a layout whose image passes `roKeepCB` is the slot array
    `renOf ps (argName j)` of the region's length at the slot of its register, for a parameter
    `j` with the region's register; `unren ps` names it back, no instruction of the image
    stores into it, and no call of the image with an array result has it as destination. -/
theorem roKeepCB_spec {σ : AbiLayout} {nm : String → String} {ps : List (String × String)}
    {sl : String → Option (String × Nat)} {ao : String → Option Nat} {img : List LinstrRM}
    (h : roKeepCB σ nm ps sl ao img = true) {p : String × Nat}
    (hp : p ∈ σ.regions) (hres : isResRegion σ p = false) :
    ∃ j, sl (slotOfReg (nm p.1)) = some (renOf ps (argName j), p.2)
      ∧ abiReg σ (argName j) = some p.1
      ∧ unren ps (renOf ps (argName j)) = argName j
      ∧ img.all (noArrWriteB (renOf ps (argName j))) = true
      ∧ callOutFreeB ao (renOf ps (argName j)) img = true := by
  obtain ⟨a, ha, hr⟩ := List.mem_filterMap.mp hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hj' : σ.args[j]? = some σ.args[j] := List.getElem?_eq_getElem hj
  have hc := List.all_eq_true.1 h j (List.mem_range.2 hj)
  rw [hj'] at hc
  unfold AbiArg.region at hr
  split at hr
  · cases hr
  · rename_i n hk
    cases hr
    simp only [hk, hres, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨j, hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (InRange8 Disjoint8)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (cellAt)

/-- A byte of the words of a region lies in the word of one of the cells of the region. -/
theorem inRange8_of_mem_regionWords {p : BitVec 64} {n : Nat} {x : BitVec 64}
    (hx : SepLogic.X86.Loc.mem x ∈ wordsLocs (regionWords p n)) :
    ∃ k, k < n ∧ InRange8 (cellAt p k) x := by
  obtain ⟨_, ⟨k, hk, rfl⟩, y, hy, he⟩ := Set.mem_iUnion₂.1 hx
  cases he
  exact ⟨k, hk, hy⟩

/-- A byte does not lie in two disjoint words. -/
theorem not_inRange8_pair {a b x : BitVec 64} (h : Disjoint8 a b) (ha : InRange8 a x)
    (hb : InRange8 b x) : False := by
  unfold Disjoint8 InRange8 at *
  bv_omega

/-- **The linked bytes of a calling body keep the read-only regions.** The conclusion of
    `LinkKeep.regionBack_linked_keep` for a program that passes the read-only check
    `regionROTB`, together with the bytes of every pointer region of the layout other than
    the region of an out result: each byte of such a region holds its value in `sa` at the
    return. -/
theorem regionBack_linked_keep_ro {σ : AbiLayout} {a : AbiNames}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {linked : List CalleeData} {P : Lprog} {bytes : List (BitVec 8)}
    (h : regionBack σ a p linked = some (P, bytes)) (hcf : p.callFree = false) {T : CalleeTab}
    (hT0 : ∃ r0, exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
      ∧ regionCallee linked (legalizeRegion p) r0.code = some (some T))
    {kind : String → CalleeKind} {q : CalleeData → List RInstr}
    (hdecq : ∀ c ∈ T.fns, decodeLprog c.bytes = some (q c))
    (hK : ∀ c ∈ T.fns, (kind c.name).Top c ∧ (kind c.name).Spec (runOf ctRegime (q c)))
    {Ec : CallEnv jasminDialect} {PT : ProcTable} (hT : ProcsAgree Ec PT)
    (hwo : ∀ f pr, f ∉ T.names → PT f = some pr → pr.WordOnly ∧ pr.RetWord)
    (hTc : ∀ c ∈ T.fns, PT c.name = some (kind c.name).summary)
    (pre post : List RInstr)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denoteAt Ec fuel V = some v) (hro : regionROTB σ a p linked = true) :
    ∃ prog sa', decodeLprog bytes = some prog
      ∧ HaltsC aMachine (pre ++ X86Backend.LprogBytesLink.shiftProg pre.length prog ++ post)
        pre.length sa sa'
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, x ∉ layoutMem σ sa → sa'.mem x = sa.mem x)
      ∧ ∀ r ∈ σ.regions, isResRegion σ r = false → ∀ x,
        SepLogic.X86.Loc.mem x ∈ wordsLocs (regionWords (sa.regs r.1) r.2) →
        sa'.mem x = sa.mem x := by
  obtain ⟨b, d, sl, D, ds, prog, fuel', t', hdec, hsep, hphys, hgateW, hok, hDt, hCF, hLk, hmem,
    hspec, hbits, hsit, hdead', hS, hOk, hMi, hfrok, himgrun, hpc0, hbne, hLv, hrelF, hacorr, hRB,
    hp0, hlen0, r0, r, cert, P0, hr0, hrw, hP0, hPP, hfb, hd, hsl⟩ :=
    regionBack_linked_setup h hcf hT0 hdecq hK hT hwo hTc sa V hV hreg fuel hv
  have hro1 : roKeepCB σ exportReg d.ps sl (calleeAOT (some T))
      (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b) = true := by
    obtain ⟨r0', hr0', hrc⟩ := hT0
    rw [hr0] at hr0'
    obtain rfl := Option.some.inj hr0'
    unfold regionROTB at hro
    simp only [hr0, hrc, hP0, ← hPP, hfb, regionWebsAt_some, hrw, ← hd, ← hsl] at hro
    exact hro
  obtain ⟨R, hR⟩ : ∃ R : String → Prop, ∀ A, R A ↔ ∃ r ∈ σ.regions, isResRegion σ r = false
      ∧ sl (slotOfReg (exportReg r.1)) = some (A, r.2)
      ∧ FrameSlotMap.baseRF σ sa d.ps b A = sa.regs r.1
      ∧ (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b).all (noArrWriteB A) = true
      ∧ callOutFreeB (calleeAOT (some T)) A
        (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b) = true :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Set (BitVec 64), ∀ x, x ∈ M ↔ x ∈ layoutMem σ sa
      ∧ ¬ ∃ r ∈ σ.regions, isResRegion σ r = false
        ∧ SepLogic.X86.Loc.mem x ∈ wordsLocs (regionWords (sa.regs r.1) r.2) :=
    ⟨{x | x ∈ layoutMem σ sa ∧ ¬ ∃ r ∈ σ.regions, isResRegion σ r = false
      ∧ SepLogic.X86.Loc.mem x ∈ wordsLocs (regionWords (sa.regs r.1) r.2)}, fun _ => Iff.rfl⟩
  have hRex : ∀ r ∈ σ.regions, isResRegion σ r = false → ∃ A, R A
      ∧ sl (slotOfReg (exportReg r.1)) = some (A, r.2)
      ∧ FrameSlotMap.baseRF σ sa d.ps b A = sa.regs r.1 := by
    intro r hr hres
    obtain ⟨j, hsl', habi, hun, hnw, hco⟩ := roKeepCB_spec hro1 hr hres
    have hb : FrameSlotMap.baseRF σ sa d.ps b (renOf d.ps (argName j)) = sa.regs r.1 := by
      simp only [FrameSlotMap.baseRF]
      rw [hun, X86Backend.ImageAddrRoute.entryBase_argName]
      simp [X86Backend.DecodeGenNode.abiBase, habi]
    exact ⟨_, (hR _).2 ⟨r, hr, hres, hsl', hb, hnw, hco⟩, hsl', hb⟩
  have hKcell : ∀ x, (∃ r ∈ σ.regions, isResRegion σ r = false
        ∧ SepLogic.X86.Loc.mem x ∈ wordsLocs (regionWords (sa.regs r.1) r.2)) →
      ∃ q A n k, sl q = some (A, n) ∧ k < n ∧ InRange8 (cellAt
        (FrameSlotMap.baseRF σ sa d.ps b A) k) x ∧ R A := by
    rintro x ⟨r, hr, hres, hx⟩
    obtain ⟨A, hRA, hsl', hb⟩ := hRex r hr hres
    obtain ⟨k, hk, hin⟩ := inRange8_of_mem_regionWords hx
    exact ⟨_, A, r.2, k, hsl', hk, by rw [hb]; exact hin, hRA⟩
  have hFK : ∀ o : Int, σ.frameLo ≤ o → o ≤ σ.frameHi → ∀ x,
      InRange8 (sa.regs "%rsp" + BitVec.ofInt 64 o) x → ¬ ∃ r ∈ σ.regions,
        isResRegion σ r = false
        ∧ SepLogic.X86.Loc.mem x ∈ wordsLocs (regionWords (sa.regs r.1) r.2) := by
    rintro o h1 h2 x hx ⟨r, hr, -, hxr⟩
    obtain ⟨k, hk, hin⟩ := inRange8_of_mem_regionWords hxr
    exact not_inRange8_pair (hreg.2.2.1 r hr k hk o h1 h2) hx hin
  have hRcell : ∀ q A n j x, sl q = some (A, n) → j < n →
      Ascent.AddrMem.InRange8 (X86Backend.ImageAddrSim.cellAt
        (FrameSlotMap.baseRF σ sa d.ps b A) j) x →
      (∃ r ∈ σ.regions, isResRegion σ r = false
        ∧ SepLogic.X86.Loc.mem x ∈ wordsLocs (regionWords (sa.regs r.1) r.2)) → R A := by
    intro q A n j x hq hj hx hK
    obtain ⟨q', A', n', k, hq', hk, hx', hRA'⟩ := hKcell x hK
    by_cases hAA : A = A'
    · subst hAA
      exact hRA'
    · exact (not_inRange8_pair (hsep.cells q A n q' A' n' j k hq hq' hj hk (Or.inl hAA)) hx
        hx').elim
  have hMro : roStores (X86Backend.ImageAddrRoute.frameE b sa) sl
      (FrameSlotMap.baseRF σ sa d.ps b) R ⊆ M := by
    intro x hx
    obtain ⟨a, hA | ⟨q, A, n, j, hq, hA, hj, rfl⟩, hxa⟩ := hx
    · obtain ⟨q, hq⟩ := hA
      refine (hMd x).2 ⟨hMi (roStores_subset R ⟨a, .inl ⟨q, hq⟩, hxa⟩), ?_⟩
      obtain ⟨hq', o, ho, rfl⟩ := X86Backend.ImageAddrFrame.frameIn_some hq
      have h := X86Backend.ImageAddrFrame.frameOkB_range hfrok hq' ho
      exact hFK _ h.1 h.2 x hxa
    · exact (hMd x).2 ⟨hMi (roStores_subset R ⟨_, .inr ⟨q, A, n, j, hq, hA, hj, rfl⟩, hxa⟩),
        fun hK => hA (hRcell q A n j x hq hj hxa hK)⟩
  have hnw : ∀ A, R A → (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b).all
      (noArrWriteB A) = true := fun A hA => by
    obtain ⟨-, -, -, -, -, h, -⟩ := (hR A).1 hA
    exact h
  have hdst : ∀ f, X86Backend.ImageAddrCall.CalledIn b f → ∀ pc,
      X86Backend.ImageAddrCallMeets.CallAt b f pc → (kind f).isOut = true →
      ¬ R (siteFn T.lookup sl b pc).1 := by
    intro f hf pc hat hout hRA
    obtain ⟨r, -, -, -, -, -, hco⟩ := (hR _).1 hRA
    obtain ⟨bi, ra, l, hb, hbi⟩ := hat
    obtain ⟨c, hc⟩ : ∃ c, T.lookup f = some c := by
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 (hmem f hf)
      cases hl : T.lookup c.name with
      | some c' => exact ⟨c', rfl⟩
      | none => exact absurd (List.find?_eq_none.1 hl c hcm) (by simp)
    obtain ⟨hcm, rfl⟩ := CalleeTab.lookup_spec hc
    have hlt : pc + 1 < b.length :=
      X86Backend.ImageAddrCallW.lt_of_call_imgGateCBW hgateW _ _ _ _ hb hbi
    obtain rfl := X86Backend.ImageAddrCall.callSitesB_call hok.callSites hb (by omega) hbi
    obtain ⟨n, hn⟩ : ∃ n, calleeAOT (some T) c.name = some n := by
      have hres := (hK c hcm).1.facts.2.2.2.2.1
      rw [hres] at hout
      cases hcr : c.res with
      | reg r => simp [hcr] at hout
      | out n kd => exact ⟨n, by simp [calleeAOT, hc, hcr]⟩
    have hi := List.mem_of_getElem?
      (X86Backend.ImageAddrCall.callImg_getElem?_call sl (siteFn T.lookup sl b) hb hlt hbi)
    exact callOutFreeB_spec hco hi (LprogIsa.shadowCall?_callShadow _ _ _) hn rfl
  obtain ⟨sA', hhalt, hsp, hkeep⟩ := haltsO_of_runChain_keep_ro hsep hphys hgateW
    hok.callSites hCF.carry (fun f hf => CalleeKind.calleeSpec_of_spec (hspec f hf))
    (O := X86Backend.Callee.oracleOf T.names
      (fun f => pre.length + (prog.length + T.entryIdx (T.symPos f)))
      (fun f => runOf ctRegime
        (X86Backend.LprogBytesLinkReloc.regionCode (T.regionEntries q) f)))
    (fun f hf _ tr _ hx => ⟨f, hmem f hf, rfl, tr, hx⟩)
    hbits (hDt ▸ hok.flags) (hDt ▸ hok.condLive) X86Backend.CheckedIsaCall.x86IsaK_checked
    (hDt ▸ X86Backend.CheckedIsaCall.deadSteps_x86K hok.deadSeg)
    (((NFProgCallTreeCallsImg.byteSegR_of_linked hCF hLk _
      (fun q hq => X86Backend.ImageAddrFrame.frameIn_eq q hq)).relocate pre
      (X86Backend.LprogBytesLink.shiftProg (pre.length + prog.length)
        (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q)) ++ post)).toW _)
    (fun p _ _ hglue hpc bi ra f l hb hbi =>
      CalleeKind.siteStep hsep hphys (hspec f ⟨p, bi, ra, l, hb, hbi⟩) hS
        (hOk f ⟨p, bi, ra, l, hb, hbi⟩) ⟨bi, ra, l, hb, hbi⟩
        (X86Backend.ImageAddrCall.callDeadSymB_spec hdead' hb hbi).1
        (X86Backend.ImageAddrCall.callDeadSymB_spec hdead' hb hbi).2 hsit
        (by simp only [callSymAt_eq_some.mpr ⟨bi, ra, l, hb, hbi⟩, Option.getD_some])
        hpc hglue)
    (M := M)
    (fun x hx => (hMd x).2 ⟨Or.inl (mem_wordsLocs (redW_mem_frameWords hfrok sa) hx), by
      obtain ⟨o, h1, h2, he⟩ := redW_mem_frameWords hfrok sa
      rw [he] at hx
      exact hFK o h1 h2 x hx⟩)
    (fun x hx => (hMd x).2 ⟨callStack_mem_layoutMem hok.stackRoom sa (.inl hx), fun hK => by
      obtain ⟨q, A, n, k, hq, hk, hin, -⟩ := hKcell x hK
      exact (hS.cells q A n k hq hk x hin).1 hx⟩)
    hMro hnw
    (fun f hf _ _ _ _ hrel hc hat => ok_foot_mem_ro (hOk f hf) hMro
      (fun x hx => (hMd x).2 ⟨callStack_mem_layoutMem hok.stackRoom sa (.inr hx), fun hK => by
        obtain ⟨q, A, n, k, hq, hk, hin, -⟩ := hKcell x hK
        exact (hS.cells q A n k hq hk x hin).2 hx⟩) hrel hc hat (hdst f hf _ hat))
    (VIR.LprogCallCut.runChain_of_run _ PT _ fuel' _ t' himgrun)
    (X86Backend.ImageAddrRoute.entryA σ sa) _ rfl
    (by rw [hpc0]; exact List.length_pos_iff.mpr hbne) hLv (hrelF _) hacorr
  have hpos : X86Backend.DecodePrintedCFG.posOf ds 0 = 0 + 1 := by
    simp [X86Backend.DecodePrintedCFG.posOf]
  rw [hpc0, hpos] at hhalt
  have h0 : X86Backend.RInstrSemantics.step aMachine
      (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
        (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) 0 sa
      = some (.go (0 + 1) (aMachine.exec sa (X86Backend.PhysAbiShape.leaFrame
          (-Int.ofNat (X86Backend.LprogBytesDecode.Params.ofBody b).frame)))) := by
    simp only [X86Backend.RInstrSemantics.step, List.getElem?_append_left hlen0, hp0]
  have hs := X86Backend.LprogBytesLink.step_relocated aMachine pre _ post h0
  rw [Nat.add_zero] at hs
  have e : pre ++ X86Backend.LprogBytesLink.shiftProg pre.length
      (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
        (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) ++ post
      = pre ++ X86Backend.LprogBytesLink.shiftProg pre.length prog
        ++ (X86Backend.LprogBytesLink.shiftProg (pre.length + prog.length)
          (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q)) ++ post) := by
    simp [X86Backend.LprogBytesLink.shiftProg_append, X86Backend.LprogBytesLink.shiftProg_shiftProg]
  refine ⟨_, sA', hdec, .go hs (X86Backend.Callee.haltsC_linked_of_haltsO_blocks
    aMachine pre _ post (fun t s sc ho => ?_) (by rw [e]; exact hhalt)), ?_, fun x hx => ?_,
    fun r hr hres x hx => ?_⟩
  · obtain ⟨f, hf, rfl, tr, hrunf⟩ := ho
    obtain ⟨A, B, hQ, hA⟩ := hRB.block f hf
    refine ⟨prog ++ X86Backend.LprogBytesLink.shiftProg prog.length A, _,
      X86Backend.LprogBytesLink.shiftProg prog.length B, ?_, ?_, hRB.callFree f hf,
      X86Backend.DecodedCT.RunL.halts hrunf⟩
    · rw [hQ]
      simp [X86Backend.LprogBytesLink.shiftProg_append,
        X86Backend.LprogBytesLink.shiftProg_shiftProg]
    · simp only [List.length_append, X86Backend.LprogBytesLink.shiftProg_length, hA]
  · rw [hsp]
    simp only [X86Backend.DecodePrintedCFG.frameRsp, BitVec.add_assoc, ← BitVec.ofInt_add]
    simp
  · rw [hkeep x (fun hM => hx ((hMd x).1 hM).1),
      (X86Backend.DecodePrinted.evalInstrA_leaFrame sa _).2]
  · rw [hkeep x (fun hM => ((hMd x).1 hM).2 ⟨r, hr, hres, hx⟩),
      (X86Backend.DecodePrinted.evalInstrA_leaFrame sa _).2]

end Back

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO
