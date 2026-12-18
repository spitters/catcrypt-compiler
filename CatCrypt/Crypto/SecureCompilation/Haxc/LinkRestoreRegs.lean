/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRegs
public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO

/-!
# The callee-saved registers a calling body saves and restores, through linked calls

A body of the compiler on a program with calls of linked kernels saves each callee-saved
register `X` to its frame slot `qsave.X` in its prologue and restores it from the slot in its
epilogue. Between the save and the restore the body may write `X` and call linked kernels.
This module states the check of that shape on the printed wire and the facts it gives. The
restoration argument the facts serve: before the save no step writes `X`; from the save to the
restore the frame word of `qsave.X` holds the entry value of `X`, since no step of the body
other than the save writes the slot and the footprint of each callee lies below the return word
of the call or in the words of a destination array (`ImageAddrCall.CallerSep`); after the
restore no step writes `X`, so a halting run of the linked bytes ends with `X` at its entry
value.

## Main results

* `restoreCallAtB`, `RestoreCallFacts`, `restoreCallAtB_facts`: the restoration check of
  one register on the wire of a calling body and the facts it gives.
* `restoreBodyB`, `restoreCallB`: the check at every callee-saved register of a body and at
  the first body of a printed program.
* `restoreBodyB_facts`, `restoreBodyB_of_restoreCallB`: the facts at every callee-saved
  register of a body that passes the check.
* `restInv_stepA`, `restInv_call`, `steps_callImgW_restore`, `haltsO_of_runChain_restore`: the
  invariant of the restoration along a step, a linked call, a segment and a chain, and the
  value of the restored register at the end of a halting run.
* `regionBack_linked_restore_regs_at`, `NFEntry.linked_restore_regs_at`: the linked bytes of a
  calling body and of an entry restore every callee-saved register.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LinkRestoreRegs

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport hiding regName
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem (slotMov?)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (slotOfReg)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemStepFrame (dstNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRegs

/-! ## 1. The check -/

section Check

/-- The instruction is a return. -/
def isRetR : LinstrR → Bool
  | .Lret => true
  | _ => false

/-- The instruction kinds between the save and the restore of a calling body: an `Lopn`, a
    label, a jump, a conditional jump (`restKindB`), a call or an alignment. -/
def midKindB : LinstrR → Bool
  | .Lcall .. | .Lalign => true
  | x => restKindB x

/-- **The restoration check of the register `X` on the wire `w` of a calling body**: the
    first save `qsave.X := X` of `X` is at `i` and the first restore `X := qsave.X` at
    `r > i`, with an instruction after `r`; every instruction before `i` is an `Lopn` that
    does not write `X`; no instruction other than the save writes `qsave.X`, and every
    instruction between the save and the restore is of `midKindB`; from `r` on every
    instruction is an `Lopn` or a return, and none after
    `r` writes `X`. Calls lie strictly between `i` and `r`. -/
def restoreCallAtB (w : List LinstrR) (X : String) : Bool :=
  match w.findIdx? (saveOfB X), w.findIdx? (restoreOfB X) with
  | some i, some r =>
      decide (i < r) && decide (r + 1 < w.length) &&
      (List.range w.length).all fun k =>
        match w[k]? with
        | some x =>
            (!decide (k < i) || (isLopnR x && !(dstNames x).contains X))
              && (k == i || ((!decide (k < r) || midKindB x)
                && !(dstNames x).contains (slotOfReg X)))
              && (!decide (r ≤ k) || isLopnR x || isRetR x)
              && (!decide (r < k) || !(dstNames x).contains X)
        | none => true
  | _, _ => false

/-- **The facts of the restoration of `X` on the wire `w` of a calling body**, at the save
    index `i` and the restore index `r`. -/
structure RestoreCallFacts (w : List LinstrR) (X : String) (i r : Nat) : Prop where
  /-- The save comes before the restore. -/
  lt : i < r
  /-- An instruction follows the restore. -/
  rlt : r + 1 < w.length
  /-- Every instruction before the save is an `Lopn` that does not write `X`. -/
  pre : ∀ k x, w[k]? = some x → k < i → isLopnR x = true ∧ X ∉ dstNames x
  /-- The save `qsave.X := X`. -/
  save : ∃ x, w[i]? = some x ∧ slotMov? x = some (slotOfReg X, X)
  /-- Every instruction other than the save does not write `qsave.X`, and before the restore
      it is of `midKindB`. -/
  mid : ∀ k x, w[k]? = some x → k ≠ i → (k < r → midKindB x = true) ∧ slotOfReg X ∉ dstNames x
  /-- The restore `X := qsave.X`. -/
  rest : ∃ x, w[r]? = some x ∧ slotMov? x = some (X, slotOfReg X)
  /-- From the restore on every instruction is an `Lopn` or a return. -/
  post : ∀ k x, w[k]? = some x → r ≤ k → isLopnR x = true ∨ isRetR x = true
  /-- No instruction after the restore writes `X`. -/
  postX : ∀ k x, w[k]? = some x → r < k → X ∉ dstNames x

/-- A wire that passes `restoreCallAtB` at `X` has the facts `RestoreCallFacts` of `X`. -/
theorem restoreCallAtB_facts {w : List LinstrR} {X : String} (h : restoreCallAtB w X = true) :
    ∃ i r, RestoreCallFacts w X i r := by
  unfold restoreCallAtB at h
  split at h
  · rename_i i r hi hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨hlt, hrl⟩, hall⟩ := h
    obtain ⟨hil, hsv, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨hrl', hrs, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hr
    have hat : ∀ k x, w[k]? = some x →
        ((!decide (k < i) || (isLopnR x && !(dstNames x).contains X))
          && (k == i || ((!decide (k < r) || midKindB x)
            && !(dstNames x).contains (slotOfReg X)))
          && (!decide (r ≤ k) || isLopnR x || isRetR x)
          && (!decide (r < k) || !(dstNames x).contains X)) = true := by
      intro k x hk
      have := hall k (List.getElem?_eq_some_iff.mp hk).1
      rwa [hk] at this
    refine ⟨i, r, ⟨hlt, hrl, fun k x hk hki => ?_,
      ⟨w[i], List.getElem?_eq_getElem hil, by simpa [saveOfB] using hsv⟩,
      fun k x hk hki => ?_,
      ⟨w[r], List.getElem?_eq_getElem hrl', by simpa [restoreOfB] using hrs⟩,
      fun k x hk hrk => ?_, fun k x hk hrk => ?_⟩⟩
    · have := hat k x hk
      simp only [hki, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true'] at this
      exact ⟨this.1.1.1.1, by simpa using this.1.1.1.2⟩
    · have := hat k x hk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hki, false_or,
        Bool.not_eq_true'] at this
      refine ⟨fun hkr => ?_, by simpa using this.1.1.2.2⟩
      rcases this.1.1.2.1 with h | h
      · simp at h
        omega
      · exact h
    · have := hat k x hk
      simp only [hrk, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true] at this
      exact this.1.2
    · have := hat k x hk
      simp only [hrk, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true'] at this
      simpa using this.2
  · cases h

/-- **The restoration check of a calling body**: `restoreCallAtB` at every callee-saved
    register `calleeSavedRegs` on the wire of the body. -/
def restoreBodyB (b : Lcmd) : Bool :=
  LprogAsmPrinter.calleeSavedRegs.all (restoreCallAtB (b.map Linstr.li_i))

/-- **The restoration check of a printed program**: its first body, when it has one, passes
    `restoreBodyB`. -/
def restoreCallB (P : Lprog) : Bool :=
  (firstBody P).all restoreBodyB

/-- A body that passes `restoreBodyB` has the facts `RestoreCallFacts` at every callee-saved
    register. -/
theorem restoreBodyB_facts {b : Lcmd} (h : restoreBodyB b = true) {X : String}
    (hX : X ∈ LprogAsmPrinter.calleeSavedRegs) :
    ∃ i r, RestoreCallFacts (b.map Linstr.li_i) X i r :=
  restoreCallAtB_facts (List.all_eq_true.mp h X hX)

/-- The first body of a program that passes `restoreCallB` passes `restoreBodyB`. -/
theorem restoreBodyB_of_restoreCallB {P : Lprog} (h : restoreCallB P = true) {b : Lcmd}
    (hb : firstBody P = some b) : restoreBodyB b = true := by
  simpa [restoreCallB, hb] using h

end Check

/-! ## 2. The invariant of the restoration -/

section Inv

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem (LstateA fstepA)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
  (stepA labelAt normA tagAt tagA bitMovB)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemCast (movImmStruct?)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (read64 InRange8 Disjoint8)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr
  (StoreIn Loc stepWrites stepA_writesIn agreeOn_iff)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe (read64_congr_range)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (fstepA_lpc)

variable {frame : String → Option (BitVec 64)} {body : Lcmd}

/-- **The invariant of the restoration of `X`** at the save index `i`, the restore index `r`,
    the frame word `c` of `qsave.X` and the entry value `V` of `X`: up to the save `X`
    holds `V`, after the save the frame word holds `V`, and after the restore `X` holds
    `V`. -/
def RestInv (X : String) (i r : Nat) (c V : BitVec 64) (sa : LstateA) : Prop :=
  (sa.reg.lpc ≤ i → sa.reg.lvm X = ⟨64, V⟩)
    ∧ (i < sa.reg.lpc → read64 sa.mem c = V)
    ∧ (r < sa.reg.lpc → sa.reg.lvm X = ⟨64, V⟩)

/-- An instruction of the wire that is neither an `Lopn` nor a return lies strictly between
    the save and the restore. -/
theorem RestoreCallFacts.between {w : List LinstrR} {X : String} {i r : Nat}
    (F : RestoreCallFacts w X i r) {k : Nat} {x : LinstrR} (hk : w[k]? = some x)
    (hl : isLopnR x = false) (hr : isRetR x = false) : i < k ∧ k < r := by
  obtain ⟨y, hy, hm⟩ := F.save
  have hki : k ≠ i := by
    rintro rfl
    rw [hk] at hy
    cases hy
    rw [(dstNames_slotMov hm).2] at hl
    cases hl
  refine ⟨?_, ?_⟩
  · by_contra h
    have := (F.pre k x hk (by omega)).1
    rw [hl] at this
    cases this
  · by_contra h
    rcases F.post k x hk (by omega) with h1 | h1 <;> simp_all

/-- A step of the address machine keeps a name that is no destination of its instruction. -/
theorem lvm_keep_of_not_dst {sa sa1 : LstateA} {zf z1 : Bool} {bi : Linstr} {X : String}
    (hb : body[sa.reg.lpc]? = some bi) (hx : X ∉ dstNames bi.li_i)
    (hst : stepA frame body sa zf = some (sa1, z1)) : sa1.reg.lvm X = sa.reg.lvm X := by
  grind [NarrowTyping.stepA_lvm_of_not_dst]

/-- A step whose stores lie outside the frame word `c` keeps the word at `c`. -/
theorem read64_keep_of_storeIn {sa sa1 : LstateA} {zf z1 : Bool} {c : BitVec 64}
    (hsto : StoreIn {x | ¬ InRange8 c x} frame body sa)
    (hst : stepA frame body sa zf = some (sa1, z1)) : read64 sa1.mem c = read64 sa.mem c := by
  have hw := agreeOn_iff.mp (stepA_writesIn frame body hst)
  exact read64_congr_range fun y hy => (hw (.mem y) fun hm => hsto y hm hy).symm

/-- **The successor of a step of the address machine**: the next instruction, or a label
    reached by a jump from an instruction that is neither an `Lopn` nor a return. -/
theorem stepA_lpc_cases {sa sa1 : LstateA} {zf z1 : Bool} {bi : Linstr}
    (hb : body[sa.reg.lpc]? = some bi) (hst : stepA frame body sa zf = some (sa1, z1)) :
    sa1.reg.lpc = sa.reg.lpc + 1
      ∨ (isLopnR bi.li_i = false ∧ isRetR bi.li_i = false
        ∧ ∃ y ii l, body[sa1.reg.lpc]? = some y ∧ y.li_i = .Llabel ii l) := by
  obtain ⟨ii, li⟩ := bi
  unfold stepA at hst
  rw [hb] at hst
  cases li with
  | Lopn ds o ss => exact .inl (fstepA_lpc _ _ _ _ _ _ hst)
  | Llabel a l =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, -⟩ := hst
    exact .inl rfl
  | Lcond c l =>
    cases c with
    | reg cc =>
      simp only at hst
      cases hp : JasminLsemAddrRun.condPol cc with
      | none => simp [hp] at hst
      | some pol =>
        simp only [hp] at hst
        split at hst
        · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hst
          obtain ⟨rfl, -⟩ := Prod.mk.inj he
          obtain ⟨hlt, hl, -⟩ := DecodePrintedCFG.labelAt_spec hq
          have hbq : body[q]? = some body[q] := List.getElem?_eq_getElem hlt
          obtain ⟨k, l', hy⟩ : ∃ k l', body[q].li_i = .Llabel k l' := by
            generalize body[q].li_i = y at hl
            cases y <;> simp [JasminLsemAddrRun.isLabelB] at hl
            exact ⟨_, _, rfl⟩
          exact .inr ⟨rfl, rfl, body[q], k, l', hbq, hy⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, -⟩ := hst
          exact .inl rfl
    | _ => simp at hst
  | _ => simp at hst

/-- A step at a move between names is the move arm of the address machine. -/
theorem stepA_of_slotMov {sa : LstateA} {bi : Linstr} {d s : String} (zf : Bool)
    (hb : body[sa.reg.lpc]? = some bi) (hm : slotMov? bi.li_i = some (d, s)) :
    stepA frame body sa zf = fstepA frame (bi.li_i, .reg none) sa zf := by
  obtain ⟨ii, li⟩ := bi
  cases li with
  | Lopn ds o ss =>
    have hmm : ds = [.reg d] ∧ ss = [.reg s] ∧ (o = "MOVQ" ∨ o = "MOV:64") := by
      unfold slotMov? at hm
      split at hm <;> simp_all
    obtain ⟨rfl, rfl, ho⟩ := hmm
    have hn : normA (.Lopn [.reg d] o [.reg s]) = .Lopn [.reg d] o [.reg s] := by
      rcases ho with rfl | rfl <;> simp [normA, X86Backend.LprogAsmPrinter.untagCaret]
    have ht : tagAt body sa.reg.lpc (.Lopn [.reg d] o [.reg s]) = .reg none := by
      rcases ho with rfl | rfl <;>
        simp [tagAt, bitMovB, movImmStruct?, tagA, X86Backend.LprogAsmPrinter.untagCaret]
    simp only [stepA, hb, hn, ht]
  | _ => simp [slotMov?] at hm

/-- **The save step** `qsave.X := X` stores the 64-bit value of `X` in the frame word of
    `qsave.X`. -/
theorem stepA_save {sa sa1 : LstateA} {zf z1 : Bool} {bi : Linstr} {X : String}
    {c V : BitVec 64} (hb : body[sa.reg.lpc]? = some bi)
    (hm : slotMov? bi.li_i = some (slotOfReg X, X)) (hc : frame (slotOfReg X) = some c)
    (hX : frame X = none) (hv : sa.reg.lvm X = ⟨64, V⟩)
    (hst : stepA frame body sa zf = some (sa1, z1)) : read64 sa1.mem c = V := by
  rw [stepA_of_slotMov zf hb hm] at hst
  have hg : sa.reg.getW X 64 = some V := by
    unfold JasminLsemWidthN.LstateN.getW
    grind
  simp only [fstepA, hm, hX, hc, hg, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨rfl, -⟩ := hst
  exact Ascent.AddrMem.read64_write64_same ..

/-- **The restore step** `X := qsave.X` loads the frame word of `qsave.X` into `X`. -/
theorem stepA_restore {sa sa1 : LstateA} {zf z1 : Bool} {bi : Linstr} {X : String}
    {c : BitVec 64} (hb : body[sa.reg.lpc]? = some bi)
    (hm : slotMov? bi.li_i = some (X, slotOfReg X)) (hc : frame (slotOfReg X) = some c)
    (hX : frame X = none) (hst : stepA frame body sa zf = some (sa1, z1)) :
    sa1.reg.lvm X = ⟨64, read64 sa.mem c⟩ := by
  rw [stepA_of_slotMov zf hb hm] at hst
  simp only [fstepA, hm, hX, hc, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨rfl, -⟩ := hst
  simp_all

/-- **A step keeps the invariant of the restoration**, when the step of an instruction other
    than the save stores outside the frame word of `qsave.X`. -/
theorem restInv_stepA {X : String} {i r : Nat} {c V : BitVec 64}
    (hF : RestoreCallFacts (body.map Linstr.li_i) X i r)
    (hc : frame (slotOfReg X) = some c) (hX : frame X = none)
    {sa sa1 : LstateA} {zf z1 : Bool} (hst : stepA frame body sa zf = some (sa1, z1))
    {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi)
    (hsto : sa.reg.lpc ≠ i → StoreIn {x | ¬ InRange8 c x} frame body sa)
    (hJ : RestInv X i r c V sa) : RestInv X i r c V sa1 := by
  have hw : (body.map Linstr.li_i)[sa.reg.lpc]? = some bi.li_i := by simp [hb]
  -- A jump comes from strictly between the save and the restore and lands there.
  have hpc : sa1.reg.lpc = sa.reg.lpc + 1
      ∨ ((i < sa.reg.lpc ∧ sa.reg.lpc < r) ∧ i < sa1.reg.lpc ∧ sa1.reg.lpc < r) := by
    rcases stepA_lpc_cases hb hst with h | ⟨hl, hr, y, ii, l, hy, hyl⟩
    · exact .inl h
    · refine .inr ⟨hF.between hw hl hr, hF.between (x := y.li_i) (by simp [hy]) ?_ ?_⟩
      · rw [hyl]; rfl
      · rw [hyl]; rfl
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have hlt : sa.reg.lpc < i := by omega
    rw [lvm_keep_of_not_dst hb (hF.pre _ _ hw hlt).2 hst]
    exact hJ.1 (by omega)
  · by_cases hpi : sa.reg.lpc = i
    · obtain ⟨x, hx, hm⟩ := hF.save
      rw [← hpi, hw] at hx
      cases hx
      exact stepA_save hb hm hc hX (hJ.1 (by omega)) hst
    · rw [read64_keep_of_storeIn (hsto hpi) hst]
      exact hJ.2.1 (by omega)
  · by_cases hpr : sa.reg.lpc = r
    · obtain ⟨x, hx, hm⟩ := hF.rest
      rw [← hpr, hw] at hx
      cases hx
      rw [stepA_restore hb hm hc hX hst]
      exact congrArg _ (hJ.2.1 (by grind only [RestoreCallFacts.lt]))
    · have hlt : r < sa.reg.lpc := by omega
      rw [lvm_keep_of_not_dst hb (hF.postX _ _ hw hlt) hst]
      exact hJ.2.2 hlt

/-! ## The stores outside one frame word -/

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN (LstateN)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrStore

/-- **The address of the store of one step, with the destination of a frame word**:
    `storeA?_cases` with each frame case at a name of `dstNames` of the instruction. -/
theorem storeA?_cases_dst {x : LinstrR} {tag : MemTag} {r : LstateN} {a : BitVec 64}
    (h : SepLogic.Addr.storeA? frame (x, tag) r = some a) :
    (∃ q, frame q = some a ∧ q ∈ dstNames x)
      ∨ (∃ b idx sc v p vi, storeIdxA? x = some (b, idx, sc, v) ∧ r.getW b 64 = some p
          ∧ r.getW idx 64 = some vi ∧ a = p + BitVec.ofNat 64 (sc * vi.toNat))
      ∨ (∃ b off v p, cellA? x = some (.st b off v) ∧ r.getW b 64 = some p
          ∧ a = p + BitVec.ofNat 64 off)
      ∨ (∃ n d b v k p, tag = .storeImm 64 n ∧ storeImmStruct? x = some (d, b, v, k)
          ∧ r.getW b 64 = some p ∧ storeImmAddr? p n k = some a) := by
  unfold SepLogic.Addr.storeA? at h
  cases tag with
  | store w n =>
    simp only at h
    cases hs : storeIdxA? x with
    | none => rw [hs] at h; cases h
    | some t =>
      obtain ⟨b, idx, sc, v⟩ := t
      rw [hs] at h
      simp only at h
      cases hp : r.getW b 64 with
      | none => rw [hp] at h; cases h
      | some p =>
        cases hvi : r.getW idx 64 with
        | none => rw [hp, hvi] at h; cases h
        | some vi =>
          rw [hp, hvi] at h
          cases h
          exact Or.inr (Or.inl ⟨b, idx, sc, v, p, vi, rfl, hp, hvi, rfl⟩)
  | reg c =>
    simp only at h
    cases hm : slotMov? x with
    | some t =>
      obtain ⟨d, src⟩ := t
      rw [hm] at h
      simp only at h
      cases hsrc : frame src with
      | some _ => rw [hsrc] at h; cases h
      | none => rw [hsrc] at h; exact Or.inl ⟨d, h, by simp [(dstNames_slotMov hm).1]⟩
    | none =>
      rw [hm] at h
      simp only at h
      cases hk : slotCmp? x with
      | some _ => rw [hk] at h; cases h
      | none =>
        rw [hk] at h
        simp only at h
        cases hc : cellA? x with
        | some op =>
          rw [hc] at h
          cases op with
          | st b off v =>
            simp only at h
            obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
            exact Or.inr (Or.inr (Or.inl ⟨b, off, v, p, rfl, hp, rfl⟩))
          | _ => simp at h
        | none =>
          rw [hc] at h
          simp only at h
          cases hy : slotCarry? frame x with
          | some t =>
            obtain ⟨lo, d, a1, s1, c1⟩ := t
            rw [hy] at h
            exact Or.inl ⟨d, h, (SepLogic.Addr.slotCarry?_names hy).1⟩
          | none =>
            rw [hy] at h
            simp only at h
            cases hi : slotImm? frame x with
            | some t =>
              obtain ⟨a', v⟩ := t
              rw [hi] at h
              cases h
              unfold slotImm? at hi
              split at hi
              · rename_i q o v'
                split_ifs at hi
                obtain ⟨⟨a2, v2⟩, ha, he⟩ := Option.map_eq_some_iff.1 hi
                simp only [Prod.mk.injEq] at he
                obtain ⟨rfl, -⟩ := he
                exact Or.inl ⟨q, ha, by simp [dstNames, JasminLsemExportRewrites.opNames]⟩
              · simp at hi
            | none =>
              rw [hi] at h
              simp only at h
              cases hv : slotCmov? frame x with
              | some t =>
                obtain ⟨d, c1, a1, b1⟩ := t
                rw [hv] at h
                exact Or.inl ⟨d, h, (SepLogic.Addr.slotCmov?_names hv).1⟩
              | none => rw [hv] at h; cases h
  | storeImm w n =>
    simp only at h
    split at h
    · next hw =>
      subst hw
      cases hs : storeImmStruct? x with
      | none => rw [hs] at h; cases h
      | some t =>
        obtain ⟨d, b, v, k⟩ := t
        rw [hs] at h
        obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.mp h
        exact Or.inr (Or.inr (Or.inr ⟨n, d, b, v, k, p, rfl, rfl, hp, ha⟩))
    · cases h
  | _ => simp at h


/-! ## The stores outside one frame slot, at a calling body -/

section Slot

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (accArr imgInstr slotOfReg)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (LprogM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (evalInstrPMemFk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrCongr (srcNames)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (StoreIn storeIn_lopn_iff stepWrites storeA?
  storeR?_of_ne_zero)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallW
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep
  (cellSt_of_gateAtW keep_of_stepA storeIn_callImgW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCellsLoop
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (carryIns classifyK)
open CatCrypt.Crypto.SecureCompilation.SepLogic (Rng)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO

variable {slotArr : String → Option (String × Nat)} {base : String → BitVec 64}
  {rsp : BitVec 64}

/-- **The words of the arrays of `slotArr`**: the bytes of the words `cellAt (base A) j`,
    `j < n`, of the arrays `(A, n)` that `slotArr` names. -/
def cellSet (slotArr : String → Option (String × Nat)) (base : String → BitVec 64) :
    Set (BitVec 64) :=
  {x | ∃ q A n j, slotArr q = some (A, n) ∧ j < n ∧ x ∈ (⟨cellAt (base A) j, 8⟩ : Rng 64)}

/-- The bytes of a word of an array of `slotArr` lie in `cellSet`. -/
theorem cell_mem_cellSet {q A : String} {n j : Nat} (hq : slotArr q = some (A, n))
    (hj : j < n) : ∀ x ∈ (⟨cellAt (base A) j, 8⟩ : Rng 64), x ∈ cellSet slotArr base :=
  fun _ hx => ⟨q, A, n, j, hq, hj, hx⟩

/-- The bytes of the `n` words of an array of length `n` of `slotArr` lie in `cellSet`. -/
theorem arr_mem_cellSet {q A : String} {n : Nat} (hq : slotArr q = some (A, n)) :
    ∀ x ∈ (⟨base A, 8 * n⟩ : Rng 64), x ∈ cellSet slotArr base := by
  intro x hx
  rw [Rng.mem_def] at hx
  refine cell_mem_cellSet (j := (x - base A).toNat / 8) hq (by simp only at hx; omega) x ?_
  rw [Rng.mem_def]
  simp only [cellAt] at hx ⊢
  bv_omega

/-- **The indexed store of an image step with carry chains, with its array**: under
    `ImgRelW` and the positionwise gate `ImgGateW` outside its exempt set, a `STOREIDX`
    through the base register `b` has scale `8`, `b` holds the pointer of an array `A`, and
    the stored word is a word of `A`, so it lies in `cellSet`. -/
theorem idxSt_cell_of_imgStepWG {c : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    {X : Nat → Prop} (hG : ImgGateW frame slotArr c X) (P : LprogM) {s t : LstateMF}
    {sa : LstateA} {zf : Bool} (hrel : ImgRelW frame slotArr base c s sa zf) {bi : Linstr}
    (hb : c[sa.reg.lpc]? = some bi) (hlt : sa.reg.lpc < c.length - 1) (hX : ¬ X sa.reg.lpc)
    (hstep : evalInstrPMemFk true P (imgInstr slotArr c sa.reg.lpc bi.li_i) s = some t)
    {d o b idx v : String} {sc : Nat} {p vi : BitVec 64}
    (ho : X86Backend.LprogAsmPrinter.untagCaret o = "STOREIDX")
    (hx : bi.li_i = .Lopn [.reg d] o [.arrIdx b idx sc, .reg v])
    (hp : sa.reg.getW b 64 = some p) (hvi : sa.reg.getW idx 64 = some vi) :
    ∃ A n, accArr slotArr c sa.reg.lpc b = some (A, n) ∧ sc = 8
      ∧ ∀ x ∈ (⟨p + BitVec.ofNat 64 (sc * vi.toNat), 8⟩ : Rng 64),
          x ∈ cellSet slotArr base := by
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
  exact ⟨A, n, hacc, rfl, cell_mem_cellSet hq (idx_lt_of_checked hstep
    (.inl ⟨_, A, A, v, rfl, by simp [storeStruct?]⟩) (hidxe.trans hvi))⟩

/-- **The zeroing of an image step with carry chains, with its array**: the zeroed words are
    the words of the array `A` whose pointer the base register holds, so they lie in
    `cellSet`. -/
theorem zarr_cell_of_imgStepWG {c : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    {X : Nat → Prop} (hG : ImgGateW frame slotArr c X) {s : LstateMF} {sa : LstateA}
    {zf : Bool} (hrel : ImgRelW frame slotArr base c s sa zf) {bi : Linstr}
    (hb : c[sa.reg.lpc]? = some bi) (hlt : sa.reg.lpc < c.length - 1) (hX : ¬ X sa.reg.lpc)
    {b : String} {n w : Nat} {p : BitVec 64}
    (hx : ∃ o, X86Backend.LprogAsmPrinter.untagCaret o = "ZEROARR"
      ∧ bi.li_i = .Lopn [] o [.reg b, .imm n, .imm w])
    (hp : sa.reg.getW b 64 = some p) :
    ∃ A, accArr slotArr c sa.reg.lpc b = some (A, n)
      ∧ ∀ x ∈ (⟨p, 8 * n⟩ : Rng 64), x ∈ cellSet slotArr base := by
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
    exact ⟨A, rfl, arr_mem_cellSet hq⟩

/-- **The constant-index store of an image step with carry chains, with its array**: the
    stored word is a word of the array `A` whose pointer the base register holds, so it lies
    in `cellSet`. -/
theorem simm_cell_of_imgStepWG {c : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    {X : Nat → Prop} (hG : ImgGateW frame slotArr c X) {s : LstateMF} {sa : LstateA}
    {zf : Bool} (hrel : ImgRelW frame slotArr base c s sa zf) {bi : Linstr}
    (hb : c[sa.reg.lpc]? = some bi) (hlt : sa.reg.lpc < c.length - 1) (hX : ¬ X sa.reg.lpc)
    {d b v : String} {k : Nat} {p : BitVec 64}
    (hx : ∃ o, X86Backend.LprogAsmPrinter.untagCaret o = "STOREIMM"
      ∧ bi.li_i = .Lopn [.reg d] o [.reg b, .reg v, .imm k])
    (hp : sa.reg.getW b 64 = some p) :
    ∃ A m, accArr slotArr c sa.reg.lpc b = some (A, m)
      ∧ ∀ x ∈ (⟨p + BitVec.ofNat 64 (8 * k), 8⟩ : Rng 64), x ∈ cellSet slotArr base := by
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
    exact ⟨A, m, rfl, cell_mem_cellSet hq hk⟩

/-- **`StoreIn` at an instruction from its stores, with the destinations of the frame
    words.** `LinkKeepRO.storeIn_of_cases` with the frame hypothesis only at the frame words
    of the names `dstNames` of the instruction. -/
theorem storeIn_of_casesD {M : Set (BitVec 64)} {c : Lcmd} {s : LstateA} {bi : Linstr}
    (hb : c[s.reg.lpc]? = some bi)
    (hF : ∀ q a, frame q = some a → q ∈ dstNames bi.li_i → ∀ x ∈ (⟨a, 8⟩ : Rng 64), x ∈ M)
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
        simp only [String.reduceEq, ↓reduceIte, MemTag.zero.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact hZ _ _ _ p ⟨o, ho, rfl⟩ hp x hx
      · cases hR
    have hz : ∀ w n, tagAt c s.reg.lpc (.Lopn ds o ss) ≠ .zero w n :=
      fun w n h => hzt ⟨w, n, h⟩
    rw [storeR?_of_ne_zero (i := (normA (.Lopn ds o ss), tagAt c s.reg.lpc (.Lopn ds o ss)))
      hz] at hR
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hR
    rcases storeA?_cases_dst ha with ⟨q, hq, hqd⟩ | ⟨b, idx, sc, v, p, vi, hs, hp, hvi, rfl⟩
      | ⟨b, off, v, p, hcl, hp, rfl⟩ | ⟨n, d, b, v, k, p, ht, hst, hp, hia⟩
    · exact hF q a hq (by rw [dstNames_normA] at hqd; exact hqd) x hx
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
          simp only [tagA, hso, String.reduceEq, ↓reduceIte, storeImmTagA,
            MemTag.storeImm.injEq, true_and] at ht
          subst ht
          rw [storeImmAddr?_of_lt p (Nat.lt_succ_self _)] at hia
          cases hia
          exact hS _ _ _ _ p ⟨o, hso, rfl⟩ hp x hx
        · cases hst
      · exact absurd ht (tagAt_ne_storeImm _ _ hso _ _)
  | _ => simp [StoreIn, stepWrites, hb]

/-- **The stores of one step of the image of a calling body, off the calls, outside the frame
    word of a slot.** Under the hypotheses of `storeIn_callImgW_ro`, when the instruction
    does not name the slot `slotOfReg X` among its destinations and `frame (slotOfReg X)` is
    the word `c`, the step stores outside the bytes of `c`. -/
theorem storeIn_slot (hsep : ImgSep frame slotArr base rsp)
    (hgate : imgGateCBW frame slotArr body = true) (P : LprogM) {s t : LstateMF} {sa : LstateA}
    {zf : Bool} (hrel : ImgRelW frame slotArr base body s sa zf)
    (hinv : CidxInv slotArr base body s) {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi)
    (hlt : sa.reg.lpc < body.length - 1) (hnc : ∀ ra tg, bi.li_i ≠ .Lcall ra tg)
    (hstep : evalInstrPMemFk true P (imgInstr slotArr body sa.reg.lpc bi.li_i) s = some t)
    {X : String} {c : BitVec 64} (hc : frame (slotOfReg X) = some c)
    (hX : slotOfReg X ∉ dstNames bi.li_i) :
    StoreIn {x | ¬ InRange8 c x} frame body sa := by
  have hcell : ∀ x ∈ cellSet slotArr base, ¬ InRange8 c x := by
    rintro x ⟨q, A, n, j, hq, hj, hx⟩ hin
    exact not_inRange8_pair (hsep.cellFrame q A n j hq hj _ c hc (faB_slotOfReg X))
      (by simpa [Rng.mem_def, InRange8] using hx) hin
  have hFr : ∀ q a, frame q = some a → q ∈ dstNames bi.li_i →
      ∀ x ∈ (⟨a, 8⟩ : Rng 64), x ∈ {x | ¬ InRange8 c x} := by
    intro q a hq hd x hx hin
    exact not_inRange8_pair (hsep.frames q (slotOfReg X) a c hq hc
      (fun h => hX (h ▸ hd))) (by simpa [Rng.mem_def, InRange8] using hx) hin
  have hG := imgGateW_of_imgGateCBW hgate
  by_cases hXe : exemptCW frame slotArr body sa.reg.lpc
  · simp only [exemptCW, hb, Option.any_some, Bool.or_eq_true] at hXe
    rcases hXe with hr | harm
    · cases hx : bi.li_i with
      | Lcall ra t => exact absurd hx (hnc ra t)
      | _ => rw [hx] at hr; simp [remoteCallB] at hr
    simp only [cidxArmCW, Bool.and_eq_true] at harm
    obtain ⟨A, n, idx, v, -, -, hst, -⟩ := cidxArmB_spec harm.1
    have he := hstep
    rw [imgInstr_cellIdxStore slotArr hst] at he
    obtain ⟨c', D, w, hx, hcp, hw, -, hD⟩ := cidxStore_addr P hrel hinv hb harm.1 hst he
    have hcl : cellA? bi.li_i = some (.st D 0 v) := by
      rw [hx]
      simp [cellA?, hcp, LprogAsmPrinter.untagCaret_of_caret_free
        (by decide : '^' ∉ "MOV:64".toList)]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hac, _⟩ :=
      cellIdxStore?_spec hst
    obtain ⟨q, -, hq, -⟩ := ImageAddrSim.accArr_spec hac
    refine storeIn_of_casesD hb hFr
      (fun d o b i sc v' p vi ho h _ _ => ?_) (fun b off v' p h hp => ?_)
      (fun b n' w p h _ => ?_) (fun d b u j p h _ => ?_)
    · rw [hx] at h
      simp at h
    · rw [hcl] at h
      cases h
      rw [hD] at hp
      cases hp
      have hm := fun y hy => hcell y (cell_mem_cellSet (base := base) hq hw y hy)
      simpa [cellAt] using hm
    · obtain ⟨_, -, h⟩ := h
      rw [hx] at h
      simp at h
    · obtain ⟨_, -, h⟩ := h
      rw [hx] at h
      simp at h
  · have hg := hG.instr _ _ hb (by omega) hXe
    refine storeIn_of_casesD hb hFr
      (fun d o b i sc v p vi ho hx hp hvi => ?_) (fun b off v p h hp => ?_)
      (fun b n' w p h hp => ?_) (fun d b u j p h hp => ?_)
    · obtain ⟨A, n, hacc, hsc, hmem⟩ :=
        idxSt_cell_of_imgStepWG hsep hG P hrel hb hlt hXe hstep ho hx hp hvi
      subst hsc
      exact fun y hy => hcell y (hmem y hy)
    · exact absurd h (cellSt_of_gateAtW hg b off v)
    · obtain ⟨A, hacc, hmem⟩ := zarr_cell_of_imgStepWG hsep hG hrel hb hlt hXe h hp
      exact fun y hy => hcell y (hmem y hy)
    · obtain ⟨A, m, hacc, hmem⟩ := simm_cell_of_imgStepWG hsep hG hrel hb hlt hXe h hp
      exact fun y hy => hcell y (hmem y hy)

open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (ACorr redW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (read64_eq_of_agree)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (Steps Halted atPc)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM findInstrMem)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
  (CalleeRun CalleeSig CalleeSpec HaltsO InFrame)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut (RunChain Glue)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (FinLea)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe
  (retWord entryOf entryOf_regs entryOf_mem retOps_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind CallAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW
  (ACorrW widenS NarrowInv narrowInv_step)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimWCond
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted
  (gpFacts evalInstrA_leaFrame)

/-- **A linked call keeps the invariant of the restoration**: the call lies strictly between
    the save and the restore, the word at `c` outside the red-zone word is the same in the
    address state and in the byte state, and the byte states before and after the call agree
    on `c`. -/
theorem restInv_call {X : String} {i r : Nat} {c V : BitVec 64}
    (hF : RestoreCallFacts (body.map Linstr.li_i) X i r)
    {sa sa2 : LstateA} {sA sA2 : AState} {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi)
    (hbi : ∃ ra t, bi.li_i = .Lcall ra t) (hpc : sa2.reg.lpc = sa.reg.lpc + 1)
    (hd : Disjoint8 (redW rsp) c)
    (hm : ∀ x, ¬ InRange8 (redW rsp) x → sa.mem x = sA.mem x)
    (hc2 : ACorr rsp sA2 sa2) (hsame : ∀ x, InRange8 c x → sA2.mem x = sA.mem x)
    (hJ : RestInv X i r c V sa) : RestInv X i r c V sa2 := by
  obtain ⟨ra, t, hbi⟩ := hbi
  have hw : (body.map Linstr.li_i)[sa.reg.lpc]? = some bi.li_i := by simp [hb]
  have hbt := hF.between hw (by rw [hbi]; rfl) (by rw [hbi]; rfl)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · grind
  · calc read64 sa2.mem c = read64 sA2.mem c := hc2.read64_eq hd
      _ = read64 sA.mem c := read64_congr_range hsame
      _ = read64 sa.mem c := (read64_eq_of_agree hm hd).symm
      _ = V := hJ.2.1 hbt.1
  · grind

/-- **The steps of a segment keep the invariant of the restoration**:
    `steps_callImgW_keep_regs` with `RestInv` at each callee-saved register whose restoration
    facts hold. -/
theorem steps_callImgW_restore (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {O : Nat → AState → AState → Prop} {prog : List RInstr} {pos : Nat → Nat}
    {tgt : String → Nat} {FinA : LstateA → AState → Prop}
    (hbytes : ByteSegW frame rsp body O prog pos tgt FinA)
    {M : Set (BitVec 64)} (hred : ∀ x, InRange8 (redW rsp) x → x ∈ M)
    (hM : imgStores frame slotArr base ⊆ M)
    {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (site : Nat → String × List String) (fn : String) :
    ∀ (n : Nat) (s u : LstateMF) (sa : LstateA) (zf : Bool) (sA : AState),
      SegStW frame slotArr base rsp body fn s sa zf sA →
      Steps I (singletonProgM fn (callImg slotArr site body)) n s u →
      ∃ sa' zf' sA', SegStW frame slotArr base rsp body fn u sa' zf' sA'
        ∧ (∀ x, x ∉ M → sA'.mem x = sA.mem x)
        ∧ (∀ (X : String) (i r : Nat) (c V : BitVec 64),
          RestoreCallFacts (body.map Linstr.li_i) X i r → frame (slotOfReg X) = some c →
          frame X = none → RestInv X i r c V sa → RestInv X i r c V sa')
        ∧ ∀ s'', HaltsO aMachine O prog (pos sa'.reg.lpc) sA' s'' →
            HaltsO aMachine O prog (pos sa.reg.lpc) sA s''
  | 0, s, u, sa, zf, sA, hst, h => by
      have hsu : s = u := Option.some.inj h
      subst hsu
      exact ⟨sa, zf, sA, hst, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ hJ => hJ, fun _ hr => hr⟩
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
          (storeIn_callImgW hsep hgate _ hrel hst.inv hb hlt hnc hck) hst1 hst.corr hA1
        have hwb : (body.map Linstr.li_i)[sa.reg.lpc]? = some bi.li_i := by simp [hb]
        have hr1 : ∀ (X : String) (i r : Nat) (c' V : BitVec 64),
            RestoreCallFacts (body.map Linstr.li_i) X i r → frame (slotOfReg X) = some c' →
            frame X = none → RestInv X i r c' V sa → RestInv X i r c' V sa1 :=
          fun X i r c' V hF hc' hX hJ => restInv_stepA hF hc' hX hst1 hb
            (fun hne => storeIn_slot hsep hgate _ hrel hst.inv hb hlt hnc hck hc'
              (hF.mid _ _ hwb hne).2) hJ
        rcases hcase with ⟨hrel1, hinv1⟩
          | ⟨⟨bp, ii, l, hbp, hlb⟩, -, hsl1, sa2, hst2, hrel2, hinv2⟩
        · obtain ⟨sa', zf', sA', hst', hm, hwr, hk⟩ :=
            steps_callImgW_restore hsep hphys hgate hsites hbytes hred hM hI site fn n c u sa1
              c.zf sA1 ⟨hfn1, hrel1, hinv1, hA1, hz1, hcy1, hn1⟩ h
          exact ⟨sa', zf', sA', hst', fun x hx => (hm x hx).trans (hm1 x hx),
            fun X i r c' V hF hc' hX hJ =>
              hwr X i r c' V hF hc' hX (hr1 X i r c' V hF hc' hX hJ),
            fun s'' hr => hk1 _ (hk _ hr)⟩
        · obtain ⟨hw1, hcs1⟩ := safeAt_label (rsp := rsp) hbp hlb
          obtain ⟨sA2, hA2, -, hz2, hcy2, hk2⟩ :=
            hbytes.step sa1 c.zf sa2 c.zf sA1 ⟨hsl1, hw1, hcs1, hn1⟩ hst2 hA1 hz1 hcy1
          have hm2 := keep_of_stepA hred hM
            (ImageAddrStore.accessIn_of_label hbp hlb).1 hst2 hA1 hA2
          obtain ⟨sa', zf', sA', hst', hm, hwr, hk⟩ :=
            steps_callImgW_restore hsep hphys hgate hsites hbytes hred hM hI site fn n c u sa2
              c.zf sA2 ⟨hfn1, hrel2, hinv2, hA2, hz2, hcy2, narrowInv_step hn1 hst2⟩ h
          exact ⟨sa', zf', sA', hst',
            fun x hx => ((hm x hx).trans (hm2 x hx)).trans (hm1 x hx),
            fun X i r c' V hF hc' hX hJ => hwr X i r c' V hF hc' hX
              (restInv_stepA hF hc' hX hst2 hbp
                (fun _ => (ImageAddrStore.accessIn_of_label hbp hlb).1)
                (hr1 X i r c' V hF hc' hX hJ)),
            fun s'' hr => hk1 _ (hk2 _ (hk _ hr))⟩

/-- **A chain of segments and calls restores the callee-saved registers a calling body saves
    and restores.** Under the hypotheses of `haltsO_of_runChain_keep_regs`, and when the frame
    words of the slots lie outside the red-zone word, the return word and the footprints of
    the callees (the frame-array words are excluded by `faB`), the machine register of a
    general-purpose name `X` whose restoration facts hold (`RestoreCallFacts`) and whose
    invariant `RestInv` holds at the start has the value `V` at the end. -/
theorem haltsO_of_runChain_restore (hsep : ImgSep frame slotArr base rsp)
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
    (hret : ∀ x, InRange8 (rsp + BitVec.ofInt 64 (-8)) x → x ∈ M)
    (hM : imgStores frame slotArr base ⊆ M)
    (hfoot : ∀ f, CalledIn body f → ∀ s sa zf sA, ImgRel frame slotArr base body s sa zf →
      ACorr rsp sA sa → CallAt body f sa.reg.lpc → ∀ ret x,
      (c f).foot (entryOf ret sA) x → x ∈ M)
    (hredc : ∀ (Y : String) (a : BitVec 64), frame (slotOfReg Y) = some a →
      Disjoint8 (redW rsp) a)
    (hretc : ∀ q a, frame q = some a → faB q = false →
      ∀ x, InRange8 (rsp + BitVec.ofInt 64 (-8)) x → ¬ InRange8 a x)
    (hfootc : ∀ f, CalledIn body f → ∀ s sa zf sA, ImgRel frame slotArr base body s sa zf →
      ACorr rsp sA sa → CallAt body f sa.reg.lpc → ∀ ret x,
      (c f).foot (entryOf ret sA) x → ∀ q a, frame q = some a → faB q = false →
      ¬ InRange8 a x)
    {s t : LstateMF}
    (hch : RunChain I T (singletonProgM fn (callImg slotArr site body)) s t) :
    ∀ sa sA, s.prog.lfn = fn → sa.reg.lpc < body.length →
      liveW D slotArr body sa.reg.lpc = false →
      ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa → ACorr rsp sA sa →
      ∃ sA', HaltsO aMachine O prog (pos sa.reg.lpc) sA sA'
        ∧ sA'.regs "%rsp" = rsp + BitVec.ofInt 64 (Int.ofNat F)
        ∧ (∀ x, x ∉ M → sA'.mem x = sA.mem x)
        ∧ ∀ (Y : String) (i r : Nat) (a V : BitVec 64),
          RestoreCallFacts (body.map Linstr.li_i) Y i r → frame (slotOfReg Y) = some a →
          gpOk Y = true → RestInv Y i r a V sa → sA'.regs (phys Y) = V := by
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
    obtain ⟨sa', zf', sA', hst', hm, hw, hk⟩ :=
      steps_callImgW_restore hsep hphys hgate hsites hbytes
      hred hM hI site fn n s' t' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn'
    obtain ⟨saE, zfE, sAE, hrelE, -, hendE, -⟩ :=
      hSeg.toEnd s' sa zf sA t' hfn' hlen hL hrel hA ⟨n, hn', hhalt'⟩
    have hend : sa'.reg.lpc + 1 = body.length := by
      rw [hst'.rel.pc, ← hrelE.pc]
      exact hendE
    have hpe : sa'.reg.lpc = body.length - 1 := by omega
    obtain ⟨-, hA2⟩ := imgRelF_of_imgRelW
      (E := D.dead (body.length - 1)) hst'.rel hst'.corr (by rw [hpe]; exact bitsDeadB_last hbits)
    obtain ⟨sA'', hrun, sB, hB, rfl⟩ := hbytes.halt (widenS sA' sa') sA' hend hA2
    refine ⟨_, hk _ hrun, ?_, fun x hx => ?_, fun Y i r a V hF hc hgp hJ => ?_⟩
    · rw [(evalInstrA_leaFrame sB _).1, ite_eq_left rfl, hB.sp]
    · rw [(evalInstrA_leaFrame sB _).2]
      have hr : ¬ InRange8 (redW rsp) x := fun h => hx (hred x h)
      exact (hB.mem x hr).symm.trans ((hA2.mem x hr).trans (hm x hx))
    · rw [(evalInstrA_leaFrame sB _).1, ite_eq_right (phys_ne_rsp hgp),
        Option.some.inj ((hB.regs Y hgp).symm.trans (hA2.regs Y hgp))]
      exact regs_of_acorrW hgp hst'.corr
        ((hw Y i r a V hF hc (hsep.gp Y hgp) hJ).2.2
          (by have := hF.rlt; simp only [List.length_map] at this; omega))
  | @call s u v t p hseg hcall _ ih =>
    intro sa sA hfn hlen hL hI0 hA
    obtain ⟨s', zf, hag, hrel⟩ := deadAgree_of_imgRelF (liveW_false_spec hL).1 hI0
    obtain ⟨n, hn, hat, i, hi, hproc⟩ := hseg
    obtain ⟨u', hn', hagu⟩ := hD n s s' u hag hn
    have hfn' : s'.prog.lfn = fn := hag.off.fn.symm.trans hfn
    have hat' : atPc (singletonProgM fn (callImg slotArr site body)) p u' :=
      ⟨hagu.off.fn.symm.trans hat.1, hagu.off.pc.symm.trans hat.2⟩
    obtain ⟨sa', zf', sA', hst', hm, hw, hk⟩ :=
      steps_callImgW_restore hsep hphys hgate hsites hbytes
      hred hM hI site fn n s' u' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn'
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
    obtain ⟨sA2, sa2, hpc2, hc2, hI2, hm2, hr2, hcont⟩ :=
      haltsO_call_keep_regs (hX f hin) hI1 hst hA2 ⟨bi, ra, (f, l), hb, hbi⟩ hprog (hCall f hin)
        (M := {x | x ∈ M ∧ ∀ q a, frame q = some a → faB q = false → ¬ InRange8 a x})
        (fun x hx => ⟨hret x (by rwa [retWord, hA2.sp] at hx),
          fun q a hq hfb => hretc q a hq hfb x (by rwa [retWord, hA2.sp] at hx)⟩)
        (fun u' zf hr ret x hf =>
          ⟨hfoot f hin u' _ zf _ hr hA2 ⟨bi, ra, l, hb, hbi⟩ ret x hf,
            fun q a hq hfb =>
              hfootc f hin u' _ zf _ hr hA2 ⟨bi, ra, l, hb, hbi⟩ ret x hf q a hq hfb⟩)
    have hpc2' : sa2.reg.lpc = sa'.reg.lpc + 1 := hpc2
    obtain ⟨sAF, hrun, hspF, hmF, hrF⟩ := ih sa2 sA2 hfv
      (by rw [hpc2']; exact lt_of_call_imgGateCBW hgate _ _ _ _ hb hbi)
      (by rw [hpc2']; exact liveW_succ_call hflags hcarry hb hbi)
      (by rw [hpc2']; exact hI2) hc2
    rw [hpc2', hbytes.pos_call _ bi ra _ hb hbi] at hrun
    exact ⟨sAF, hk _ (hcont _ hrun), hspF,
      fun x hx => ((hmF x hx).trans (hm2 x fun h => hx h.1)).trans (hm x hx),
      fun Y i' r a V hF hc hgp hJ => hrF Y i' r a V hF hc hgp
        (restInv_call hF hb ⟨ra, (f, l), hbi⟩ hpc2' (hredc Y a hc) hA2.mem hc2
          (fun x hx => hm2 x fun h => h.2 (slotOfReg Y) a hc (faB_slotOfReg Y) hx)
          (hw Y i' r a V hF hc (hsep.gp Y hgp) hJ))⟩

/-- The bytes of two disjoint eight-byte words are distinct: a byte of the word at `a` is no
    byte of the word at `c`. -/
theorem not_inRange8_of_disjoint8 {a c x : BitVec 64} (h : Disjoint8 a c) (hx : InRange8 a x) :
    ¬ InRange8 c x := by
  unfold CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem.InRange8
  (hyp_unfold; grind)

/-- **The footprint of a callee at a call site, against the words of the arrays**:
    `LinkKeep.ok_foot_mem` with the words of the arrays of `slotArr` (`cellSet`) in place of
    the stores of the image. -/
theorem ok_foot_mem_cells {k : CalleeKind} {site : Nat → String × List String} {f : String}
    {G : Nat} (hk : k.Ok frame slotArr base rsp body site f G) {M : Set (BitVec 64)}
    (hM : cellSet slotArr base ⊆ M)
    (hG : ∀ x, InFrame (rsp + BitVec.ofInt 64 (-8)) G x → x ∈ M)
    {s : LstateMF} {sa : LstateA} {zf : Bool} {sA : AState}
    (hrel : ImgRel frame slotArr base body s sa zf) (hc : ACorr rsp sA sa)
    (hcall : CallAt body f sa.reg.lpc) (ret : Nat) (x : BitVec 64)
    (hx : k.sig.foot (entryOf ret sA) x) : x ∈ M := by
  have he : (entryOf ret sA).regs "%rsp" = rsp + BitVec.ofInt 64 (-8) := by
    rw [entryOf_regs, ite_eq_left rfl, retWord, hc.sp]
  have hout : ∀ {F n : Nat} {po q A : String}, F ≤ G → gpOk po = true →
      sa.reg.getW po 64 = some (base A) → slotArr q = some (A, n) →
      (InFrame ((entryOf ret sA).regs "%rsp") F x
        ∨ ∃ j < n, InRange8 (cellAt ((entryOf ret sA).regs (phys po)) j) x) → x ∈ M := by
    intro F n po q A hF hgp hptr hq h
    rcases h with h | ⟨j, hj, h⟩
    · exact hG x (he ▸ inFrame_mono_of_le hF h)
    · rw [entryOf_regs, ite_eq_right (gpFacts hgp).physNe,
        Option.some.inj ((hc.regs po hgp).symm.trans hptr)] at h
      exact hM (cell_mem_cellSet hq hj x (by rw [Rng.mem_def]; exact h))
  cases k with
  | word c res pr room =>
    obtain ⟨-, hF, -, -⟩ := hk
    exact hG x (he ▸ hF _ x hx)
  | outO l ps po n =>
    obtain ⟨hL, hle, -, hentry, hqA⟩ := hk
    obtain ⟨q, hq⟩ := hqA _ hcall
    exact hout hle hL.po_gp (hentry s sa zf sA hrel hc hcall).1 hq
      (LinkedFnCallee.footBelowOut_outSig hL _ x hx)
  | ins l ps res =>
    obtain ⟨hL, -, -, hle, -, -⟩ := hk
    exact hG x (he ▸ inFrame_mono_of_le hle
      (LinkedFnContract.footBelow_contractSig hL.result _ _ _ x hx))
  | outC l ps po n =>
    obtain ⟨hL, -, -, hle, hqA, hA, hpar, -⟩ := hk
    obtain ⟨q, hq⟩ := hqA _ hcall
    exact hout hle hL.po_gp
      ((List.forall₂_iff_zip.1 (hpar s sa zf sA hrel hc hcall)).2 (hA _ hcall)).2.2 hq
      (LinkedFnContract.footBelowOut_contractSig hL _ _ _ x hx)

end Slot

end Inv

/-! ## 3. The frame words of the saved registers -/

section Frame

open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (InRange8 Disjoint8 disjoint8_add_ofInt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (redW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (frameRsp)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (frameE)

/-- **The frame word of a saved callee-saved register.** A body whose wire saves the
    callee-saved register `X` to its slot `qsave.X` (`RestoreCallFacts`) has a frame word at
    that slot. -/
theorem frameE_slotOfReg {b : Lcmd} (sa : AState) {X : String} {i r : Nat}
    (hF : RestoreCallFacts (b.map Linstr.li_i) X i r)
    (hX : X ∈ LprogAsmPrinter.calleeSavedRegs) :
    ∃ c, frameE b sa (slotOfReg X) = some c := by
  have hbn : slotOfReg X ∈ ImageAddrFrame.bodyNamesI b := by
    obtain ⟨x, hx, hm⟩ := hF.save
    rw [List.getElem?_map] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [ImageAddrFrame.bodyNamesI, List.mem_flatMap]
    refine ⟨y, List.mem_of_getElem? hy, ?_⟩
    rcases ImageAddrSim.slotMov?_cases hm with h | h <;>
      simp [h, JasminLsemExportRewrites.instrNames, JasminLsemExportRewrites.opNames]
  have hoff : ((LprogBytes.spillQsaveOff (LprogAsmPrinter.frameSize b)
      (if LprogAsmPrinter.bodyIsU64 b then 64 else 32) (slotOfReg X)
      (LprogAsmPrinter.qsaveBytesFor b)).or
        ((faParts? (slotOfReg X)).map fun p => (p.1 : Int))).isSome = true := by
    generalize LprogAsmPrinter.frameSize b = F
    generalize LprogAsmPrinter.qsaveBytesFor b = Q
    simp only [LprogAsmPrinter.calleeSavedRegs, List.mem_cons, List.mem_nil_iff,
      or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LprogBytes.spillQsaveOff, LprogAsmPrinter.qsaveFrameOff, slotOfReg, hasPrefix,
        LprogAsmPrinter.qsaveSlot]
  have hm : slotOfReg X ∈ ImageAddrFrame.frameNames b :=
    List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hbn, hoff⟩
  apply ImageAddrRoute.frameE_some
  simp [ImageAddrFrame.frameMark, hm]

/-- **The frame words of a calling body miss the red-zone word.** Under the frame check, the
    check that the frame offsets are non-negative and a frame range of the layout at most
    `2 ^ 64 - 8` bytes wide, every frame word of the body is disjoint from the red-zone word
    of its frame address. -/
theorem redW_disjoint_frameE {σ : AbiLayout} {b : Lcmd} {G : Nat}
    (hf : ImageAddrFrame.frameOkB σ b = true) (hn : ImageAddrCall.frameNonnegB b G = true)
    (hspan : σ.frameHi - σ.frameLo ≤ 2 ^ 64 - 8) (sa : AState) {q : String} {a : BitVec 64}
    (ha : frameE b sa q = some a) : Disjoint8 (redW (frameRsp b sa)) a := by
  obtain ⟨hq, o, ho, rfl⟩ := ImageAddrFrame.frameIn_some ha
  have h0 : 0 ≤ o := by
    have := List.all_eq_true.mp hn o (ImageAddrFrame.mem_frameOffs hq ho)
    simp only [decide_eq_true_eq] at this
    exact this.1
  have hr := ImageAddrFrame.frameOkB_range hf hq ho
  have hd := ImageAddrFrame.frameOkB_red hf
  rw [redW_frameRsp]
  have hc : LprogBytes.cmovRedZone = -128 := rfl
  exact disjoint8_add_ofInt _ _ _ (by omega) (by omega)

end Frame

/-! ## 4. The linked bytes of a calling body -/

section Back

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport hiding regName
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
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
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrStore (imgStores)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe
  (retWord entryOf entryOf_regs entryOf_mem retOps_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
  (CalleeRun CalleeSig CalleeSpec HaltsO InFrame)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (StoreIn)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState InRange8)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)

open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (ProcTable)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (runOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (HaltsC)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep (regionBack_linked_setup
  callStack_mem_layoutMem ok_foot_mem)

/-- **The linked bytes of a calling body restore the stack register, keep the memory outside
    the layout and restore the callee-saved registers.** The conclusion of
    `LinkKeep.regionBack_linked_keep_at` for a printed body `b` whose decoded program is
    `prog` (`LinkedProgMap`), together with the register conjunct of the same run: when the
    first body of `P` passes the restoration check (`restoreCallB`) and the frame range of the
    layout is at most `2 ^ 64 - 8` bytes wide, every callee-saved register holds its value in
    `sa` at the return. On a calling body the premise `noDstB` of
    `regionBack_linked_keep_regs_at` fails at each callee-saved register, since the body saves
    and restores it; this theorem is the register statement for calling bodies. The body `b` is
    the first body of the printed program `P`. -/
theorem regionBack_linked_restore_regs_at {σ : AbiLayout} {a : AbiNames}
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
    (hv : p.denoteAt Ec fuel V = some v) (hres : restoreCallB P = true)
    (hspan : σ.frameHi - σ.frameLo ≤ 2 ^ 64 - 8) :
    ∃ (b : Lcmd) (ds : _) (prog : List RInstr) (sa' : AState), decodeLprog bytes = some
        (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
          (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q)))
      ∧ X86Backend.LprogBytesLinkReloc.LinkedProgMap b ds
        (fun f => prog.length + T.entryIdx (T.symPos f))
        (X86Backend.LprogBytesDecode.Params.ofBody b).frame prog
      ∧ HaltsC aMachine (pre ++ X86Backend.LprogBytesLink.shiftProg pre.length
        (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
          (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) ++ post)
        pre.length sa sa'
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, x ∉ layoutMem σ sa → sa'.mem x = sa.mem x)
      ∧ firstBody P = some b
      ∧ ∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x := by
  obtain ⟨b, d, sl, D, ds, prog, fuel', t', hdec, hsep, hphys, hgateW, hok, hDt, hCF, hLk, hmem,
    hspec, hbits, hsit, hdead', hS, hOk, hMi, hfrok, himgrun, hpc0, hbne, hLv, hrelF, hacorr, hRB,
    hp0, hlen0, -, -, -, -, -, -, -, -, hfb, -, -⟩ :=
    regionBack_linked_setup h hcf hT0 hdecq hK hT hwo hTc sa V hV hreg fuel hv
  obtain ⟨sA', hhalt, hsp, hkeep, hregs⟩ := haltsO_of_runChain_restore hsep hphys hgateW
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
    (M := layoutMem σ sa)
    (fun x hx => Or.inl (mem_wordsLocs (redW_mem_frameWords hfrok sa) hx))
    (fun x hx => callStack_mem_layoutMem hok.stackRoom sa (.inl hx)) hMi
    (fun f hf _ _ _ _ hrel hc hat => ok_foot_mem (hOk f hf) hMi
      (fun x hx => callStack_mem_layoutMem hok.stackRoom sa (.inr hx)) hrel hc hat)
    (fun Y a ha => redW_disjoint_frameE hfrok hok.frameNonneg hspan sa ha)
    (fun q a hq _ x hx hxa => by
      obtain ⟨o, ho, rfl⟩ := hS.frames q a hq
      exact above_not_retWord _ x o (by omega) hxa hx)
    (fun f hf _ _ _ _ hrel hc hat ret x hx q a hq hfa =>
      ok_foot_mem_cells (hOk f hf) (M := {y | ¬ InRange8 a y})
        (fun y ⟨q', A, n, j, hq', hj, hy⟩ =>
          not_inRange8_of_disjoint8 (hsep.cellFrame q' A n j hq' hj q a hq hfa)
            (by rwa [CatCrypt.Crypto.SecureCompilation.SepLogic.Rng.mem_def] at hy))
        (fun y hy hya => by
          obtain ⟨o, ho, rfl⟩ := hS.frames q a hq
          exact above_not_inFrame _ y o _ ho hya hy) hrel hc hat ret x hx)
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
  refine ⟨b, ds, prog, sA', hdec, hLk, .go hs (X86Backend.Callee.haltsC_linked_of_haltsO_blocks
    aMachine pre _ post (fun t s sc ho => ?_) (by rw [e]; exact hhalt)), ?_, fun x hx => ?_,
    hfb, fun x hx => ?_⟩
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
  · rw [hkeep x hx, (X86Backend.DecodePrinted.evalInstrA_leaFrame sa _).2]
  · rw [calleeSaved_eq_map_phys] at hx
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hx
    have hgp : gpOk Y = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
      rcases hY with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hX : Y ∈ LprogAsmPrinter.calleeSavedRegs := by
      simp only [LprogAsmPrinter.calleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hY ⊢
      exact hY
    obtain ⟨i, r, hF⟩ := restoreBodyB_facts (restoreBodyB_of_restoreCallB hres hfb) hX
    obtain ⟨c, hc⟩ := frameE_slotOfReg sa hF hX
    rw [hregs Y i r c _ hF hc hgp ⟨fun _ => lvm_of_acorr hgp hacorr, by rw [hpc0]; omega,
        by rw [hpc0]; omega⟩, (X86Backend.DecodePrinted.evalInstrA_leaFrame sa _).1,
      ite_eq_right (phys_ne_rsp hgp)]

open CatCrypt.Crypto.Hax (LinkedFn) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg) in
/-- **Every halting run of the bytes of an entry with linked calls restores the stack register,
    keeps the memory outside the layout and restores the callee-saved registers.** The
    conclusion of `NFEntry.linked_keep_at`, together with the register conjunct of
    `regionBack_linked_restore_regs_at`: when the first body of the printed program `P`
    passes the restoration check (`restoreCallB`) and the frame range of the layout is at most
    `2 ^ 64 - 8` bytes wide, every callee-saved register holds its value in `sa` at the
    return. The check needs no clobber premise on the linked kernels: the restoration invariant
    holds across a call whose footprint lies outside the frame words of the saved slots. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.Haxc.NFEntry.linked_restore_regs_at (E : NFEntry)
    {s : E.Src} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hnd : ((E.linked s).map (·.name)).Nodup)
    (hk : ∀ l ∈ E.linked s, LinkedKernel l)
    {q0 : Σ t : NFDialect.NfTy,
      NFProg NFDialect.nfDialect (CatCrypt.Crypto.Hax.ImpToNF.entryCtx (NFToRoute.abiEntry σ))
        [t]}
    (hq0 : E.toNF σ s = some q0)
    {p : NFProg jasminDialect (nfCtx σ)
      [CryptoToJasminCom.mapTy (CatCrypt.Crypto.Hax.NFToCat.catTy q0.1)]}
    (hp : (extChain (E.decls s) _ q0.1).run q0.2 = some p) (hcf : p.callFree = false)
    (h1 : compileRegion σ (E.names fname σ) p ((E.linked s).filterMap LinkedFn.calleeData)
      = some (P, bytes))
    (pre post : List RInstr)
    (sa : AState) (hsep : σ.Regions sa) (v : _root_.Hax.Value) (hrun : E.Runs σ s sa v)
    {prog : List RInstr} (hd : decodeLprog bytes = some prog)
    {sa' : AState}
    (hh : HaltsC aMachine (pre ++ shiftProg pre.length prog ++ post) pre.length sa sa')
    (hres : restoreCallB P = true) (hspan : σ.frameHi - σ.frameLo ≤ 2 ^ 64 - 8) :
    sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, x ∉ layoutMem σ sa → sa'.mem x = sa.mem x)
      ∧ ∀ x ∈ DecodedCT.calleeSaved, sa'.regs x = sa.regs x := by
  obtain ⟨-, w, -, h1, hcfw, hden⟩ := compileRegion_ctx (nfCtx_wide σ) h1
  have hcf' := hcfw.trans hcf
  obtain ⟨T, hpin, hsub, hne, -, hcalls, -, -⟩ := regionBack_correct_linked_multi h1 hcf'
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨l0, -, -⟩ := List.mem_filterMap.mp (hsub.subset hc0)
  -- The linked kernel of each function of the table, at its kind and its decoded block.
  have hkind : ∀ c ∈ T.fns, ∃ l ∈ E.linked s, l.calleeData = some c ∧ c.name = l.name
      ∧ moduleKind (E.linked s) (.ins l0 [] "") c.name = kernelKind l c
      ∧ decodeLprog c.bytes = some (moduleBlock (E.linked s) c.name)
      ∧ SepLogic.SContract (runOf ctRegime (moduleBlock (E.linked s) c.name)) l.contract := by
    intro c hc
    obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp (hsub.subset hc)
    obtain ⟨-, hn, -, -, -, hb, -⟩ := CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc
    have hf := find?_name_of_nodup hnd hl
    obtain ⟨q, hq, hm⟩ := (hk l hl).contract_code hlc
    have hbl : moduleBlock (E.linked s) c.name = q := by
      rw [hb] at hq
      simp [moduleBlock, hn, hf, hq]
    exact ⟨l, hl, hlc, hn, by simp [moduleKind, hn, hf, hlc], by rw [hbl]; exact hq,
      by rw [hbl]; exact hm⟩
  -- The source run and the summaries at the functions of the table alone.
  let ls := (E.linked s).filter fun l => T.names.contains l.name
  have hmemls : ∀ g, g ∈ ls.map (·.name) ↔ g ∈ T.names := by
    intro g
    constructor
    · intro hg
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      simpa [CalleeTab.names] using (List.mem_filter.mp hl).2
    · intro hg
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨l, hl, -, hn, -⟩ := hkind c hc
      refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hn.symm⟩
      simpa [← hn, CalleeTab.names] using List.mem_map_of_mem (f := (·.name)) hc
  have henv : linkedEnvOn (E.linked s) (ls.map (·.name)) = linkedEnvOn (E.linked s) T.names := by
    unfold linkedEnvOn
    congr 1
    funext g vals
    by_cases hg : g ∈ T.names
    · simp [hg, (hmemls g).mpr hg]
    · have hg' : g ∉ ls.map (·.name) := fun h => hg ((hmemls g).mp h)
      simp [hg, hg']
  have hT : ProcsAgree (linkedEnvOn (E.linked s) T.names) (summaryTableL ls) := by
    rw [← henv]
    exact procsAgree_summaryTableL hnd (fun l hl => (List.mem_filter.mp hl).1)
      (fun l hl => (hk l (List.mem_filter.mp hl).1).sem_kinds)
      (fun l hl => (hk l (List.mem_filter.mp hl).1).res_slice)
  have hwo : ∀ f pr, f ∉ T.names → summaryTableL ls f = some pr → pr.WordOnly ∧ pr.RetWord := by
    intro f pr hf ht
    obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.mp ht
    have hlf : l.name = f := by simpa using List.find?_some hl
    exact absurd ((hmemls f).mp (List.mem_map.mpr ⟨l, List.mem_of_find?_eq_some hl, hlf⟩)) hf
  have hTc : ∀ c ∈ T.fns, summaryTableL ls c.name
      = some (moduleKind (E.linked s) (.ins l0 [] "") c.name).summary := by
    intro c hc
    obtain ⟨l, hl, hlc, hn, hkk, -⟩ := hkind c hc
    obtain ⟨-, -, hsum, -⟩ := (hk l hl).kind_facts hlc
    have hlT : l ∈ ls := List.mem_filter.mpr ⟨hl, by
      simpa [← hn, CalleeTab.names] using List.mem_map_of_mem (f := (·.name)) hc⟩
    have hfind := find?_name_of_nodup (hnd.sublist (List.filter_sublist.map _)) hlT
    rw [hkk, hsum, hn, summaryTableL, hfind]
    rfl
  obtain ⟨k, V, x, hV, -, hx⟩ := E.run_linkedEnv hq0 hp hsep hrun
  have hx' : (VIR.NarrowWords.castProg (nfCtx_wide σ) rfl w).denoteAt
      (linkedEnvOn (E.linked s) T.names) k V =
        some (HVector.cons (VIR.NarrowWords.transTy x) .nil) := by
    rw [denoteAt_linkedEnvOn hcalls, hden, hx]
    rfl
  obtain ⟨b, ds, prog0, sa1, hd', -, hh', hsp, hkeep, -, hregs⟩ :=
    regionBack_linked_restore_regs_at h1 hcf' hpin
    (kind := moduleKind (E.linked s) (.ins l0 [] ""))
    (q := fun c => moduleBlock (E.linked s) c.name)
    (fun c hc => by
      obtain ⟨l, -, -, -, -, hq, -⟩ := hkind c hc
      exact hq)
    (fun c hc => by
      obtain ⟨l, hl, hlc, -, hkk, -, hm⟩ := hkind c hc
      obtain ⟨htop, hspec, -, -⟩ := (hk l hl).kind_facts hlc
      rw [hkk]
      exact ⟨htop, hspec _ hm⟩)
    hT hwo hTc pre post sa V hV hsep k hx' hres hspan
  have e := Option.some.inj (hd'.symm.trans hd)
  rw [← e] at hh
  obtain rfl := halts_det hh hh'
  exact ⟨hsp, hkeep, hregs⟩

end Back

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkRestoreRegs
