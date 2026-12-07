/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCellFold
public import CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW

@[expose] public section

set_option autoImplicit false

/-!
# Cell accesses on the image route

A printed straight body accesses a word array at a constant index through a cell name
`mem.B.off` of a pointer register `B` reloaded from the slot of an array `A`
(`JasminLsemAddrMem.cellA?`). This module simulates such a body with the image machinery
of `ImageAddrSim`, unchanged, run on the cell body `cellBody`: the body with each cell
access rewritten to the frame-word move `MOVQ D, memName A off` or `MOVQ memName A off, S`,
under a frame map that gives the cell name `memName A off` the address of the word. On the
address machine the cell access and the frame-word move address the same word when `B`
holds the pointer of `A` (`stepA_cellBody`).

## Main definitions

* `cellMove`, `cellBody`: the frame-word move of a cell access, and the cell body.

## Main results

* `cellBody_getElem?`, `accArr_cellBody`: the cell body position by position.
* `tagAt_cellBody`: the tag of the address machine at a position is that of the cell body.
* `stepA_cellBody`: at a cell access whose base holds the pointer of its array, the address
  machine steps the body as the cell body.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem (LinstrRM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (slotOfReg accArr imgInstr
  reloadOf reloadOf_succ_some reloadOf_succ_lopn reloadOf_succ_none_eq reloadOf_succ_faLoad
  faLoad? faLoad?_of_slotMov faLoadInto? faLoadInto?_eq_some faLoadInto?_of_none dstHitB
  bitStore? bitStore?_of_ne bitStore?_of_bitStoreB cellIdxStore? cellIdxStore?_of_ne
  imgInstr_zeroArr imgInstr_storeImm baseReload? baseReload?_of_ne)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (LoadSafeAt)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (read64 write64)

/-! ## 1. The cell body -/

/-- The frame-word move of the cell access `i` at position `k` of `body`: the load
    `MOVQ D, memName A off` or the store `MOVQ memName A off, S`, with `A` the array whose
    pointer the base register holds there (`accArr`); every other instruction, the address
    `LEA:64 d, mem.B.off` of a cell among them, itself. -/
def cellMove (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) (i : Linstr) :
    Linstr :=
  match cellA? i.li_i with
  | some (.ld D B off) =>
      match accArr slotArr body k B with
      | some (A, _) => ⟨i.li_ii, .Lopn [.reg D] "MOVQ" [.reg (memName A off)]⟩
      | none => i
  | some (.st B off S) =>
      match accArr slotArr body k B with
      | some (A, _) => ⟨i.li_ii, .Lopn [.reg (memName A off)] "MOVQ" [.reg S]⟩
      | none => i
  | _ => i

/-- **The cell body**: every cell access replaced by its frame-word move. -/
def cellBody (slotArr : String → Option (String × Nat)) (body : Lcmd) : Lcmd :=
  body.mapIdx (cellMove slotArr body)

theorem cellBody_getElem? (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) :
    (cellBody slotArr body)[k]? = (body[k]?).map (cellMove slotArr body k) := by
  simp [cellBody, List.getElem?_mapIdx]

theorem cellBody_length (slotArr : String → Option (String × Nat)) (body : Lcmd) :
    (cellBody slotArr body).length = body.length := by
  simp [cellBody]

theorem cellMove_of_none {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {i : Linstr} (h : cellA? i.li_i = none) : cellMove slotArr body k i = i := by
  simp [cellMove, h]

theorem cellMove_of_lea {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {i : Linstr} {D B : String} {off : Nat} (h : cellA? i.li_i = some (.lea D B off)) :
    cellMove slotArr body k i = i := by
  simp [cellMove, h]

theorem cellA_some {x : LinstrR} {c : CellOp} (h : cellA? x = some c) :
    ∃ d o n, x = .Lopn [.reg d] o [.reg n] ∧
      (LprogAsmPrinter.untagCaret o = "LOAD:64" ∨ LprogAsmPrinter.untagCaret o = "STORE:64"
        ∨ LprogAsmPrinter.untagCaret o = "LEA:64" ∨ LprogAsmPrinter.untagCaret o = "MOV:64") := by
  unfold cellA? at h
  split at h
  · rename_i d o n
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · exact ⟨d, o, n, rfl, Or.inl h1⟩
    · exact ⟨d, o, n, rfl, Or.inr (Or.inl h2)⟩
    · exact ⟨d, o, n, rfl, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨d, o, n, rfl, Or.inr (Or.inr (Or.inr h4))⟩
  · cases h

/-- The tag of an `Lopn` whose `untagCaret` is a cell mnemonic is the register tag. -/
theorem tagAt_of_untagCaret_cell (body : Lcmd) (k : Nat) {d n o : String}
    (ho : LprogAsmPrinter.untagCaret o = "LOAD:64" ∨ LprogAsmPrinter.untagCaret o = "STORE:64"
      ∨ LprogAsmPrinter.untagCaret o = "LEA:64" ∨ LprogAsmPrinter.untagCaret o = "MOV:64") :
    tagAt body k (.Lopn [.reg d] o [.reg n]) = .reg none := by
  rw [tagAt_of_ne (by simp [JasminLsemCast.movImmStruct?])]
  rcases ho with h | h | h | h <;> simp [tagA, h]

/-- A 64-bit move that `cellA?` reads as a cell access has a cell name among its operands. -/
theorem cellA_mov64 {d n : String} {c : CellOp}
    (h : cellA? (.Lopn [.reg d] "MOV:64" [.reg n]) = some c) :
    ((cellParts? d).isSome || (cellParts? n).isSome) = true := by
  cases hd : cellParts? d <;> cases hn : cellParts? n <;>
    simp_all [cellA?, LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "MOV:64".toList)]

theorem slotMov_cell {x : LinstrR} {c : CellOp} (h : cellA? x = some c) : slotMov? x = none := by
  obtain ⟨d, o, n, rfl, ho⟩ := cellA_some h
  by_cases hm : o = "MOV:64"
  · subst hm
    simp [slotMov?, cellA_mov64 h]
  · have hq : o ≠ "MOVQ" := by
      rintro rfl
      rw [LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "MOVQ".toList)] at ho
      simp at ho
    simp [slotMov?, hm, hq]

/-- The slot moves of the cell body name no array slot: each frame-word move of a cell has
    no array-slot operand. -/
def CellNoSlot (slotArr : String → Option (String × Nat)) (body : Lcmd) : Prop :=
  ∀ k i d q, body[k]? = some i → slotMov? (cellMove slotArr body k i).li_i = some (d, q) →
    cellA? i.li_i ≠ none → slotArr d = none ∧ slotArr q = none

theorem cellA_ld {x : LinstrR} {D B : String} {off : Nat} (h : cellA? x = some (.ld D B off)) :
    ∃ m n, x = .Lopn [.reg D] m [.reg n] ∧
      (LprogAsmPrinter.untagCaret m = "LOAD:64" ∨ LprogAsmPrinter.untagCaret m = "MOV:64")
      ∧ cellParts? n = some (B, off) := by
  unfold cellA? at h
  split at h
  · rename_i d o n
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨_, n, rfl, Or.inl h1, hp⟩
    · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
      cases he
    · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
      cases he
    · split at h
      · cases h
      · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact ⟨_, n, rfl, Or.inr h4, hp⟩
  · cases h

theorem cellA_st {x : LinstrR} {B S : String} {off : Nat} (h : cellA? x = some (.st B off S)) :
    ∃ m n, x = .Lopn [.reg n] m [.reg S] ∧
      (LprogAsmPrinter.untagCaret m = "STORE:64" ∨ LprogAsmPrinter.untagCaret m = "MOV:64")
      ∧ cellParts? n = some (B, off) := by
  unfold cellA? at h
  split at h
  · rename_i d o n
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
      cases he
    · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨_, d, rfl, Or.inl h2, hp⟩
    · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
      cases he
    · split at h
      · rename_i p hp
        cases h
        exact ⟨_, d, rfl, Or.inr h4, hp⟩
      · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
        cases he
  · cases h

/-- **A cell load steps on the address machine** to the word at the address in its base plus
    its offset, whichever of `LOAD:64` and `MOV:64` reads it. -/
theorem fstepA_cellLd (frame : String → Option (BitVec 64)) {x : LinstrR} {D B : String}
    {off : Nat} (hc : cellA? x = some (.ld D B off)) {sa : LstateA} {p : BitVec 64}
    (hB : sa.reg.getW B 64 = some p) (zf : Bool) :
    fstepA frame (x, .reg none) sa zf
      = some ({ sa with reg := (sa.reg.setReg D
          (read64 sa.mem (p + BitVec.ofNat 64 off))).nextPc }, zf) := by
  have hm := slotMov_cell hc
  obtain ⟨m, n, rfl, -, -⟩ := cellA_ld hc
  simp [fstepA, hm, slotCmp?, hc, hB]

/-- **A 64-bit move into a cell steps on the address machine as the cell store.** -/
theorem fstepA_mov64_store (frame : String → Option (BitVec 64)) {n S : String}
    {p : String × Nat} (hn : cellParts? n = some p) (sa : LstateA) (zf : Bool) :
    fstepA frame (.Lopn [.reg n] "MOV:64" [.reg S], .reg none) sa zf
      = fstepA frame (.Lopn [.reg n] "STORE:64" [.reg S], .reg none) sa zf := by
  simp [fstepA, slotMov?, slotCmp?, cellA?, hn,
    LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "MOV:64".toList),
    LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "STORE:64".toList)]

theorem cellA_lea {x : LinstrR} {D B : String} {off : Nat}
    (h : cellA? x = some (.lea D B off)) :
    ∃ m n, x = .Lopn [.reg D] m [.reg n] ∧ LprogAsmPrinter.untagCaret m = "LEA:64"
      ∧ cellParts? n = some (B, off) := by
  unfold cellA? at h
  split at h
  · rename_i d o n
    dsimp only at h
    split_ifs at h with h1 h2 h3
    · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
      cases he
    · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
      cases he
    · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨_, n, rfl, h3, hp⟩
    · split at h
      · cases h
      · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.mp h
        cases he
  · cases h

theorem hasPrefix_memName (A : String) (off : Nat) : hasPrefix (memName A off) "mem." = true := by
  simp [hasPrefix, memName, List.isPrefixOf]

theorem hasPrefix_of_cellParts {n : String} {p : String × Nat} (h : cellParts? n = some p) :
    hasPrefix n "mem." = true := by
  unfold cellParts? at h
  split at h
  · assumption
  · cases h

/-- A general-purpose name is no cell name. -/
theorem hasPrefix_gpName {r : String} (h : JasminLsemAddrImage.gpNameB r = true) :
    hasPrefix r "mem." = false := by
  simp only [JasminLsemAddrImage.gpNameB, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

/-- A general-purpose name of `DecodePrinted.gpOk` is no cell name. -/
theorem hasPrefix_of_gpOk {r : String} (h : DecodePrinted.gpOk r = true) :
    hasPrefix r "mem." = false := by
  have hm := DecodePrinted.mem_gpList h
  simp only [DecodePrinted.gpList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

/-- A reload that the body shows, of a name that is no cell name, is one the cell body
    shows: the scan passes the frame-word move of a cell access exactly where it passes the
    access, since the move writes the access's destination register or a cell name that is
    no array slot (`CellNoSlot`), and the cell body keeps the pointer load of a frame array,
    which is no cell access. -/
theorem reloadOf_cellBody {slotArr : String → Option (String × Nat)} {body : Lcmd}
    (hN : CellNoSlot slotArr body) {q : String} :
    ∀ {k : Nat} {b : String}, hasPrefix b "mem." = false → reloadOf slotArr body k b = some q →
      reloadOf slotArr (cellBody slotArr body) k b = some q
  | 0, _, _, h => by cases h
  | k + 1, b, hpb, h => by
      cases hbk : body[k]? with
      | none => simp [reloadOf, hbk] at h
      | some j =>
          have hb' : (cellBody slotArr body)[k]? = some (cellMove slotArr body k j) := by
            rw [cellBody_getElem?, hbk]; rfl
          cases hm : slotMov? j.li_i with
          | some p =>
              obtain ⟨d, q0⟩ := p
              have hc : cellA? j.li_i = none := by
                cases hc : cellA? j.li_i with
                | none => rfl
                | some c => rw [slotMov_cell hc] at hm; cases hm
              rw [cellMove_of_none hc] at hb'
              rw [reloadOf_succ_some hbk hm] at h
              rw [reloadOf_succ_some hb' hm]
              split_ifs at h ⊢ with h1 h3 h2
              · simp only [Bool.and_eq_true] at h3
                exact reloadOf_cellBody hN (hasPrefix_gpName h3.2) h
              · exact h
              · exact reloadOf_cellBody hN hpb h
          | none =>
              rcases hl : faLoadInto? slotArr b j.li_i with _ | q'
              swap
              · -- the load of a frame array into the scanned name
                have hlea := faLoadInto?_eq_some.1 hl
                rw [cellMove_of_none (ImageAddrSimW.cellA?_faLoad hlea)] at hb'
                rw [reloadOf_succ_faLoad hbk hlea] at h
                rw [reloadOf_succ_faLoad hb' hlea]
                exact h
              obtain ⟨ds, o, ss, hx, hnd, h'⟩ := reloadOf_succ_none_eq hbk hm b h
              have hIH := reloadOf_cellBody hN hpb h'
              cases hc : cellA? j.li_i with
              | none =>
                  rw [cellMove_of_none hc] at hb'
                  rw [reloadOf_succ_lopn hb' hm hx, hnd]
                  exact hIH
              | some c =>
                  cases c with
                  | ld D B off =>
                      obtain ⟨_, n, hxn, -, -⟩ := cellA_ld hc
                      rw [hxn] at hx
                      obtain ⟨rfl, -, -⟩ := LinstrR.Lopn.inj hx
                      simp only [List.any_cons, List.any_nil, Bool.or_false, dstHitB,
                        Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnd
                      cases hacc : accArr slotArr body k B with
                      | some Am =>
                        obtain ⟨A, m⟩ := Am
                        have hmv : cellMove slotArr body k j
                            = ⟨j.li_ii, .Lopn [.reg D] "MOVQ" [.reg (memName A off)]⟩ := by
                          simp only [cellMove, hc, hacc]
                        rw [hmv] at hb'
                        have hm' : slotMov? (LinstrR.Lopn [.reg D] "MOVQ" [.reg (memName A off)])
                            = some (D, memName A off) := by simp [slotMov?]
                        rw [reloadOf_succ_some hb' hm', ite_eq_right hnd.1,
                          ite_eq_left (by simpa using hnd.2)]
                        exact hIH
                      | none =>
                        have hmv : cellMove slotArr body k j = j := by
                          simp only [cellMove, hc, hacc]
                        rw [hmv] at hb'
                        rw [reloadOf_succ_lopn hb' hm hxn]
                        simp only [List.any_cons, List.any_nil, Bool.or_false, dstHitB,
                          hnd.2, beq_iff_eq, hnd.1, ite_false]
                        exact hIH
                  | st B off S =>
                      obtain ⟨_, n, hxn, -, -⟩ := cellA_st hc
                      cases hacc : accArr slotArr body k B with
                      | some Am =>
                        obtain ⟨A, m⟩ := Am
                        have hmv : cellMove slotArr body k j
                            = ⟨j.li_ii, .Lopn [.reg (memName A off)] "MOVQ" [.reg S]⟩ := by
                          simp only [cellMove, hc, hacc]
                        rw [hmv] at hb'
                        have hm' : slotMov? (LinstrR.Lopn [.reg (memName A off)] "MOVQ" [.reg S])
                            = some (memName A off, S) := by simp [slotMov?]
                        have hsl := (hN k j (memName A off) S hbk (by rw [hmv]; exact hm')
                          (by rw [hc]; simp)).1
                        have hne : memName A off ≠ b := fun e => by
                          rw [← e, hasPrefix_memName] at hpb; cases hpb
                        rw [reloadOf_succ_some hb' hm', ite_eq_right hne, ite_eq_left (by simp [hsl])]
                        exact hIH
                      | none =>
                        have hmv : cellMove slotArr body k j = j := by
                          simp only [cellMove, hc, hacc]
                        rw [hmv] at hb'
                        rw [reloadOf_succ_lopn hb' hm hx, hnd]
                        exact hIH
                  | lea D B off =>
                      rw [cellMove_of_lea hc] at hb'
                      rw [reloadOf_succ_lopn hb' hm hx, hnd]
                      exact hIH

/-- The array of an access in the body, through a name that is no cell name, is its array in
    the cell body. -/
theorem accArr_cellBody {slotArr : String → Option (String × Nat)} {body : Lcmd}
    (hN : CellNoSlot slotArr body) {k : Nat} {b : String} (hpb : hasPrefix b "mem." = false)
    {p : String × Nat} (h : accArr slotArr body k b = some p) :
    accArr slotArr (cellBody slotArr body) k b = some p := by
  unfold accArr at h ⊢
  obtain ⟨q, hr, hq⟩ := Option.bind_eq_some_iff.mp h
  rw [reloadOf_cellBody hN hpb hr]
  exact hq

/-- The frame-word move of an instruction names a name that is no cell name exactly where the
    instruction does, and reads it as a one-bit value exactly where the instruction does. -/
theorem cellMove_names (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    {d : String} (hd : hasPrefix d "mem." = false) (i : Linstr) :
    namesB d (cellMove slotArr body k i).li_i = namesB d i.li_i
      ∧ bitUseB d (cellMove slotArr body k i).li_i = bitUseB d i.li_i := by
  unfold cellMove
  split
  · rename_i D B off hc
    obtain ⟨_, nm, hx, -, hn⟩ := cellA_ld hc
    have hnd : nm ≠ d := fun e => by rw [← e, hasPrefix_of_cellParts hn] at hd; cases hd
    split
    · rename_i A _ _
      have hmd : memName A off ≠ d := fun e => by rw [← e, hasPrefix_memName] at hd; cases hd
      simp [hx, namesB, opNamesB, bitUseB, carryUseB, condUseB, beq_eq_false_iff_ne.2 hnd,
        beq_eq_false_iff_ne.2 hmd]
    · exact ⟨rfl, rfl⟩
  · rename_i B off S hc
    obtain ⟨_, nm, hx, -, hn⟩ := cellA_st hc
    have hnd : nm ≠ d := fun e => by rw [← e, hasPrefix_of_cellParts hn] at hd; cases hd
    split
    · rename_i A _ _
      have hmd : memName A off ≠ d := fun e => by rw [← e, hasPrefix_memName] at hd; cases hd
      simp [hx, namesB, opNamesB, bitUseB, carryUseB, condUseB, beq_eq_false_iff_ne.2 hnd,
        beq_eq_false_iff_ne.2 hmd]
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The tag of an instruction at a position is the same in the body and in the cell body. -/
theorem tagAt_cellBody (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (x : LinstrR) : tagAt (cellBody slotArr body) k x = tagAt body k x := by
  have hb : bitMovB (cellBody slotArr body) k x = bitMovB body k x := by
    unfold bitMovB
    split
    · rename_i d n _
      cases hd : hasPrefix d "mem."
      · have hc : bitInNext (cellBody slotArr body) k d = bitInNext body k d := by
          unfold bitInNext
          apply useFirst_congr
          · simp [cellBody_length]
          · intro i h h'
            simp only [List.getElem_drop, cellBody, List.getElem_mapIdx]
            exact cellMove_names slotArr body _ hd _
        rw [hc]
      · simp
    · rfl
  simp [tagAt, hb]

/-- **A cell load on the address machine is its frame-word move** when its base holds the
    pointer `p` of its array and the cell name has the address `p + off`. -/
theorem stepA_cellBody_ld {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {body : Lcmd} {sa : LstateA} {zf : Bool}
    {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi) {D B : String} {off : Nat}
    (hc : cellA? bi.li_i = some (.ld D B off)) {A : String} {n : Nat}
    (hacc : accArr slotArr body sa.reg.lpc B = some (A, n)) {p : BitVec 64}
    (hp : sa.reg.getW B 64 = some p)
    (hfr : frame (memName A off) = some (p + BitVec.ofNat 64 off)) :
    stepA frame body sa zf = stepA frame (cellBody slotArr body) sa zf := by
  obtain ⟨mm, nm, hx, hmm, hn⟩ := cellA_ld hc
  have hb2 : (cellBody slotArr body)[sa.reg.lpc]?
      = some ⟨bi.li_ii, .Lopn [.reg D] "MOVQ" [.reg (memName A off)]⟩ := by
    rw [cellBody_getElem?, hb]
    simp [cellMove, hc, hacc]
  have hc' := hc
  rw [hx] at hc'
  rw [stepA_lopn frame hb hx, stepA_lopn frame hb2 rfl, hx]
  have h1 : normA (.Lopn [.reg D] mm [.reg nm])
      = .Lopn [.reg D] (LprogAsmPrinter.untagCaret mm) [.reg nm] :=
    NarrowTyping.normA_of_untagCaret rfl (by rcases hmm with h | h <;> rw [h] <;> decide)
  have h2 : tagAt body sa.reg.lpc (.Lopn [.reg D] mm [.reg nm]) = .reg none :=
    tagAt_of_untagCaret_cell body _ (by rcases hmm with h | h <;> simp [h])
  have h3 : normA (.Lopn [.reg D] "MOVQ" [.reg (memName A off)])
      = .Lopn [.reg D] "MOVQ" [.reg (memName A off)] :=
    normA_of_caret_free (by decide)
  have h4 : tagAt (cellBody slotArr body) sa.reg.lpc
      (.Lopn [.reg D] "MOVQ" [.reg (memName A off)]) = .reg none := by
    rw [tagAt_of_ne (by simp [JasminLsemCast.movImmStruct?])]; simp [tagA, width_tag]
  rw [h1, h2, h3, h4, fstepA_cellLd frame ((cellA?_untagCaret _ _ _).trans hc') hp,
    fstepA_slotLoad frame (d := D) (q := memName A off) (by simp [slotMov?]) hfr]

/-- **A cell store on the address machine is its frame-word move** when its base holds the
    pointer `p` of its array, the cell name has the address `p + off`, and the stored
    register has no frame word. -/
theorem stepA_cellBody_st {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {body : Lcmd} {sa : LstateA} {zf : Bool}
    {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi) {B S : String} {off : Nat}
    (hc : cellA? bi.li_i = some (.st B off S)) {A : String} {n : Nat}
    (hacc : accArr slotArr body sa.reg.lpc B = some (A, n)) {p : BitVec 64}
    (hp : sa.reg.getW B 64 = some p)
    (hfr : frame (memName A off) = some (p + BitVec.ofNat 64 off)) (hS : frame S = none) :
    stepA frame body sa zf = stepA frame (cellBody slotArr body) sa zf := by
  obtain ⟨mm, nm, hx, hmm, hn⟩ := cellA_st hc
  have hb2 : (cellBody slotArr body)[sa.reg.lpc]?
      = some ⟨bi.li_ii, .Lopn [.reg (memName A off)] "MOVQ" [.reg S]⟩ := by
    rw [cellBody_getElem?, hb]
    simp [cellMove, hc, hacc]
  rw [stepA_lopn frame hb hx, stepA_lopn frame hb2 rfl, hx]
  have h1 : normA (.Lopn [.reg nm] mm [.reg S])
      = .Lopn [.reg nm] (LprogAsmPrinter.untagCaret mm) [.reg S] :=
    NarrowTyping.normA_of_untagCaret rfl (by rcases hmm with h | h <;> rw [h] <;> decide)
  have h2 : tagAt body sa.reg.lpc (.Lopn [.reg nm] mm [.reg S]) = .reg none :=
    tagAt_of_untagCaret_cell body _ (by rcases hmm with h | h <;> simp [h])
  have h0 : fstepA frame (.Lopn [.reg nm] (LprogAsmPrinter.untagCaret mm) [.reg S], .reg none) sa zf
      = fstepA frame (.Lopn [.reg nm] "STORE:64" [.reg S], .reg none) sa zf := by
    rcases hmm with h | h <;> rw [h]
    exact fstepA_mov64_store frame hn sa zf
  have h3 : normA (.Lopn [.reg (memName A off)] "MOVQ" [.reg S])
      = .Lopn [.reg (memName A off)] "MOVQ" [.reg S] :=
    normA_of_caret_free (by decide)
  have h4 : tagAt (cellBody slotArr body) sa.reg.lpc
      (.Lopn [.reg (memName A off)] "MOVQ" [.reg S]) = .reg none := by
    rw [tagAt_of_ne (by simp [JasminLsemCast.movImmStruct?])]; simp [tagA, width_tag]
  rw [h1, h2, h3, h4, h0]
  cases hv : sa.reg.getW S 64 with
  | some v =>
      rw [fstepA_stm frame hn hp hv, fstepA_slotStore frame (by simp [slotMov?]) hS hfr sa zf hv]
  | none =>
      cases h1 : sa.reg.getW S 1 <;>
        simp [fstepA, slotMov?, slotCmp?, cellA?, hn, hp, hv, h1, hfr, hS,
          LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "STORE:64".toList)]

theorem cellMove_lret {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {i : Linstr} : (cellMove slotArr body k i).li_i = .Lret ↔ i.li_i = .Lret := by
  unfold cellMove
  cases hc : cellA? i.li_i with
  | none => rfl
  | some c =>
      obtain ⟨d, o, n, hx, -⟩ := cellA_some hc
      cases c with
      | ld D B off =>
          simp only
          split <;> simp [hx]
      | st B off S =>
          simp only
          split <;> simp [hx]
      | lea D B off => rfl

theorem haltedA_cellBody (slotArr : String → Option (String × Nat)) (body : Lcmd)
    (sa : LstateA) : haltedA (cellBody slotArr body) sa = haltedA body sa := by
  unfold haltedA
  rw [cellBody_getElem?]
  cases hb : body[sa.reg.lpc]? with
  | none => rfl
  | some bi =>
      simp only [Option.map_some]
      have h := cellMove_lret (slotArr := slotArr) (body := body) (k := sa.reg.lpc) (i := bi)
      generalize cellMove slotArr body sa.reg.lpc bi = bj at h
      obtain ⟨ii, li⟩ := bi
      obtain ⟨jj, lj⟩ := bj
      simp only at h
      by_cases hr : li = .Lret
      · subst hr
        rw [h.mpr rfl]
      · have hr' : lj ≠ .Lret := fun e => hr (h.mp e)
        cases li <;> cases lj <;> simp_all

theorem loadSafeAt_cellBody (slotArr : String → Option (String × Nat)) (rsp : BitVec 64)
    (body : Lcmd) (sa : LstateA) :
    LoadSafeAt rsp (cellBody slotArr body) sa ↔ LoadSafeAt rsp body sa := by
  cases hb : body[sa.reg.lpc]? with
  | none =>
      unfold LoadSafeAt
      rw [cellBody_getElem?, hb]
      simp
  | some bi =>
      have hbC : (cellBody slotArr body)[sa.reg.lpc]?
          = some (cellMove slotArr body sa.reg.lpc bi) := by
        rw [cellBody_getElem?, hb]
        rfl
      cases hc : cellA? bi.li_i with
      | none =>
          rw [cellMove_of_none hc] at hbC
          unfold LoadSafeAt
          rw [hbC, hb]
      | some c =>
          obtain ⟨d, o, n, hx, ho⟩ := cellA_some hc
          have hn1 : ∀ D B I, normA bi.li_i ≠ .Lopn [.reg D] "LOADIDX" [.arrIdx B I 8] := by
            intro D B I he
            rw [hx] at he
            simp [normA] at he
          have hn2 : ∀ D B I, normA (cellMove slotArr body sa.reg.lpc bi).li_i
              ≠ .Lopn [.reg D] "LOADIDX" [.arrIdx B I 8] := by
            intro D B I he
            unfold cellMove at he
            rw [hc] at he
            cases c with
            | ld D' B' off =>
                simp only at he
                split at he
                · simp [normA] at he
                · exact hn1 D B I he
            | st B' off S =>
                simp only at he
                split at he
                · simp [normA] at he
                · exact hn1 D B I he
            | lea D' B' off => exact hn1 D B I he
          exact ⟨fun _ => loadSafe_of hb hn1, fun _ => loadSafe_of hbC hn2⟩

/-- **An instruction that the cell body keeps steps alike in the body and the cell body**,
    when it is no conditional branch. -/
theorem stepA_cellBody_of_fix {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {body : Lcmd} {sa : LstateA} {zf : Bool}
    {b0 : Linstr} (hb0 : body[sa.reg.lpc]? = some b0)
    (hfix : cellMove slotArr body sa.reg.lpc b0 = b0)
    (hnc : ∀ cc l, b0.li_i ≠ .Lcond cc l) :
    stepA frame body sa zf = stepA frame (cellBody slotArr body) sa zf := by
  have hbC : (cellBody slotArr body)[sa.reg.lpc]? = some b0 := by
    rw [cellBody_getElem?, hb0, Option.map_some, hfix]
  unfold stepA
  rw [hbC, hb0]
  obtain ⟨ii, li⟩ := b0
  cases li with
  | Lcond c l => exact absurd rfl (hnc c l)
  | _ => simp only [tagAt_cellBody]

/-- The frame-word move of an instruction is the instruction itself or a `MOVQ` between
    names. -/
theorem cellMove_eq_or (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (i : Linstr) :
    cellMove slotArr body k i = i ∨
      ∃ D S, (cellMove slotArr body k i).li_i = .Lopn [.reg D] "MOVQ" [.reg S] := by
  unfold cellMove
  split
  · split
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl
  · split
    · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- Past a move into a name other than `b`, or past an `Lopn` that is no move and loads no
    frame array into `b`, the scan `reloadOf` stops with `none` or continues one instruction
    back. -/
theorem reloadOf_succ_pass {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {j : Linstr} (hb : body[k]? = some j) {b : String}
    (hj : (∃ d q, slotMov? j.li_i = some (d, q) ∧ d ≠ b) ∨
      (slotMov? j.li_i = none ∧ ∃ ds o ss, j.li_i = .Lopn ds o ss))
    (hl : faLoadInto? slotArr b j.li_i = none := by
      first
        | assumption
        | exact faLoadInto?_of_none (by assumption)
        | simp [faLoadInto?, faLoad?, *]) :
    reloadOf slotArr body (k + 1) b = none
      ∨ reloadOf slotArr body (k + 1) b = reloadOf slotArr body k b := by
  rcases hj with ⟨d, q, hm, hd⟩ | ⟨hm, ds, o, ss, hx⟩
  · rw [reloadOf_succ_some hb hm]
    simp only [hd, ↓reduceIte]
    split_ifs <;> simp
  · rw [reloadOf_succ_lopn hb hm hx, hl]
    split_ifs <;> simp

/-- **The base of an indexed store through a cell holds no array pointer.** At an indexed
    store through a cell of the cell body (`cellIdxStore?`), the base register of the store
    is reloaded from no array slot in the body: the address `LEA:64 D, (B, X, 8)` two
    instructions before writes it, and the load of the value in between writes another
    name. -/
theorem accArr_of_cellIdxStore {slotArr : String → Option (String × Nat)} {body : Lcmd}
    {k : Nat} {i : LinstrR} {p : String × Nat × (String ⊕ Nat) × String}
    (h : cellIdxStore? slotArr (cellBody slotArr body) k i = some p) {B S : String} {off : Nat}
    (hc : cellA? i = some (.st B off S)) : accArr slotArr body k B = none := by
  obtain ⟨A, n, q, v⟩ := p
  obtain ⟨c, D, B', X, d1, s, l, r, m, rfl, hcD, h3, -, hl, hli, -, -, hm, hm', hd1, -, -⟩ :=
    JasminLsemAddrImage.cellIdxStore?_spec h
  have hcB : cellA? (.Lopn [.reg c] "MOV:64" [.reg v]) = some (.st D 0 v) := by
    simp [cellA?, hcD, LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "MOV:64".toList)]
  rw [hcB] at hc
  cases hc
  have hk1 : k = (k - 1) + 1 := by omega
  have hk2 : k - 1 = (k - 2) + 1 := by omega
  rw [cellBody_getElem?] at hl hm
  obtain ⟨x, hx, hxm⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨y, hy, hyl⟩ := Option.map_eq_some_iff.mp hl
  have hyli : y.li_i = .Lopn [.reg B] "LEA:64" [.arrIdx B' X 8] := by
    rcases cellMove_eq_or slotArr body (k - 2) y with he | ⟨D0, S0, he⟩
    · rw [← hyl, he] at hli; exact hli
    · rw [hyl, hli] at he; simp at he
  have hym : slotMov? y.li_i = none := by rw [hyli]; simp [slotMov?]
  have hy0 : reloadOf slotArr body (k - 2 + 1) B = none := by
    rw [reloadOf_succ_lopn hy hym hyli]; simp [dstHitB, hyli, faLoadInto?, faLoad?]
  have hxl : faLoad? slotArr x.li_i = none := by
    cases hl0 : faLoad? slotArr x.li_i with
    | none => rfl
    | some e =>
        rw [cellMove_of_none (ImageAddrSimW.cellA?_faLoad hl0)] at hxm
        subst hxm
        rw [(JasminLsemAddrImage.faLoad?_eq_some.1 hl0).1] at hm'
        simp [JasminLsemAddrImage.cellOpMov?, slotMov?] at hm'
  have hx0 := reloadOf_succ_pass (slotArr := slotArr) (b := B) hx (by
    cases hcx : cellA? x.li_i with
    | some op =>
        obtain ⟨d, o, n, hxe, -⟩ := cellA_some hcx
        exact Or.inr ⟨slotMov_cell hcx, _, _, _, hxe⟩
    | none =>
        rw [cellMove_of_none hcx] at hxm
        subst hxm
        unfold JasminLsemAddrImage.cellOpMov? at hm'
        cases hsm : slotMov? x.li_i with
        | some ds =>
            obtain ⟨d, q0⟩ := ds
            rw [hsm] at hm'
            simp only [Option.some.injEq, Prod.mk.injEq] at hm'
            exact Or.inl ⟨d, q0, rfl, hm'.1 ▸ hd1⟩
        | none =>
            rw [hsm] at hm'
            refine Or.inr ⟨rfl, ?_⟩
            obtain ⟨ii, li⟩ := x
            cases li with
            | Lopn ds o ss => exact ⟨ds, o, ss, rfl⟩
            | _ => simp at hm')
  have h0 : reloadOf slotArr body k B = none := by
    rw [← hk1] at hx0
    rcases hx0 with h0 | h0
    · exact h0
    · rw [h0, hk2]; exact hy0
  simp [accArr, h0]

/-- **An indexed store through a cell is its own frame-word move**: its base register holds
    no array pointer (`accArr_of_cellIdxStore`). -/
theorem cellMove_of_cellIdxStore {slotArr : String → Option (String × Nat)} {body : Lcmd}
    {k : Nat} {i : Linstr} {p : String × Nat × (String ⊕ Nat) × String}
    (h : cellIdxStore? slotArr (cellBody slotArr body) k i.li_i = some p) :
    cellMove slotArr body k i = i := by
  obtain ⟨A, n, q, v⟩ := p
  obtain ⟨c, D, -, -, -, -, -, -, -, hi, hcD, -⟩ := JasminLsemAddrImage.cellIdxStore?_spec h
  have hcB : cellA? i.li_i = some (.st D 0 v) := by
    rw [hi]
    simp [cellA?, hcD, LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "MOV:64".toList)]
  simp only [cellMove, hcB, accArr_of_cellIdxStore h hcB]

/-- At a position whose frame-word move is checked to be no indexed store through a cell,
    the instruction of the body is none either: an indexed store through a cell is its own
    frame-word move. -/
theorem cellIdxStore?_of_cellBody {slotArr : String → Option (String × Nat)} {body : Lcmd}
    {k : Nat} {b0 : Linstr} (hb0 : body[k]? = some b0)
    (hg : ∀ i, (cellBody slotArr body)[k]? = some i →
      cellIdxStore? slotArr (cellBody slotArr body) k i.li_i = none) :
    cellIdxStore? slotArr (cellBody slotArr body) k b0.li_i = none := by
  cases hw : cellIdxStore? slotArr (cellBody slotArr body) k b0.li_i with
  | none => rfl
  | some p =>
      have hbC : (cellBody slotArr body)[k]? = some b0 := by
        rw [cellBody_getElem?, hb0, Option.map_some, cellMove_of_cellIdxStore hw]
      rw [← hw]
      exact hg b0 hbC

/-- An indexed store through a cell is a register instruction of the gate (`icase`). -/
theorem icase_of_cellIdxStore (frame : String → Option (BitVec 64))
    {slotArr : String → Option (String × Nat)} {c : Lcmd} {k : Nat} {x : LinstrR}
    {p : String × Nat × (String ⊕ Nat) × String}
    (h : cellIdxStore? slotArr c k x = some p) : icase frame x = .reg := by
  obtain ⟨A, n, q, v⟩ := p
  obtain ⟨cc, D, -, -, -, -, -, -, -, rfl, hcD, -⟩ := JasminLsemAddrImage.cellIdxStore?_spec h
  simp [icase, slotMov?, hcD, LprogAsmPrinter.untagCaret_of_caret_free
    (by decide : '^' ∉ "MOV:64".toList), castTagW, slotCmp?,
    normA_of_caret_free (show '^' ∉ "MOV:64".toList by decide)]

/-- **The gate `imgGateB` refuses an indexed store through a cell.** -/
theorem cellIdxStore?_of_imgGateB {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {c : Lcmd}
    (hg : imgGateB frame slotArr c = true) {k : Nat} {i : Linstr} (hb : c[k]? = some i) :
    cellIdxStore? slotArr c k i.li_i = none := by
  cases hs : cellIdxStore? slotArr c k i.li_i with
  | none => rfl
  | some p =>
      have hnr : i.li_i ≠ .Lret := by
        obtain ⟨A, n, q, v⟩ := p
        obtain ⟨cc, -, -, -, -, -, -, -, -, hx, -⟩ := JasminLsemAddrImage.cellIdxStore?_spec hs
        rw [hx]; simp
      have hg' := (imgGateB_at hg hb hnr).2
      simp only [instrGateB, icase_of_cellIdxStore frame hs, Bool.and_eq_true] at hg'
      rw [cellIdxStore?_of_regGateB hg'.1.1] at hs
      cases hs

/-- **The instruction gate `instrGateBW` refuses an indexed store through a cell.** -/
theorem cellIdxStore?_of_instrGateBW {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {c : Lcmd} {k : Nat} {x : LinstrR}
    (hg : ImageAddrSimW.instrGateBW frame slotArr c k x = true) :
    cellIdxStore? slotArr c k x = none := by
  cases hs : cellIdxStore? slotArr c k x with
  | none => rfl
  | some p =>
      obtain ⟨A, n, q, v⟩ := p
      obtain ⟨cc, D, -, -, -, -, -, -, -, hx, hcD, -⟩ := JasminLsemAddrImage.cellIdxStore?_spec hs
      have hic := icase_of_cellIdxStore frame hs
      subst hx
      simp only [ImageAddrSimW.instrGateBW, ImageAddrSimW.gateAtW, hic, Bool.and_eq_true] at hg
      rw [show ImageAddrSimW.carryI? (.Lopn [.reg cc] "MOV:64" [.reg v]) = none by
          simp [ImageAddrSimW.carryI?],
        show JasminLsemCast.movImmStruct? (.Lopn [.reg cc] "MOV:64" [.reg v]) = none by
          simp [JasminLsemCast.movImmStruct?], bitStore?_of_ne (by simp),
        show faLoad? slotArr (.Lopn [.reg cc] "MOV:64" [.reg v]) = none by simp [faLoad?]] at hg
      rw [ImageAddrSimW.cellIdxStore?_of_regArmW hg.2] at hs
      cases hs

/-- **The gate `imgGateBW` refuses an indexed store through a cell.** -/
theorem cellIdxStore?_of_imgGateBW {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {c : Lcmd}
    (hg : ImageAddrSimW.imgGateBW frame slotArr c = true) {k : Nat} {i : Linstr}
    (hb : c[k]? = some i) : cellIdxStore? slotArr c k i.li_i = none := by
  cases hs : cellIdxStore? slotArr c k i.li_i with
  | none => rfl
  | some p =>
      obtain ⟨A, n, q, v⟩ := p
      obtain ⟨cc, -, -, -, -, -, -, -, -, hx, -⟩ := JasminLsemAddrImage.cellIdxStore?_spec hs
      rw [← hs]
      exact cellIdxStore?_of_instrGateBW (ImageAddrSimW.imgGateBW_at hg hb (by rw [hx]; simp)).2

/-! ## 2. One step of a straight body -/

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (LprogM singletonProgM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (evalInstrPMemFk)

/-- **One step of the image of a straight body.** At a position that is no conditional
    branch, a checked step of the image instruction of a body that passes the gate is matched
    by one step of the address machine. The cases of `ImageAddrSim.img_step` without the
    branch. -/
theorem img_stepStraight {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {c : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    (hphys : JasminLsemAddrImage.physImgB slotArr c = true)
    (hgate : imgGateB frame slotArr c = true)
    (P : LprogM) {s t : LstateMF} {sa : LstateA}
    (hrel : ImgRel frame slotArr base c s sa s.zf) {bi : Linstr}
    (hb : c[sa.reg.lpc]? = some bi) (hlt : sa.reg.lpc < c.length - 1)
    (hnc : ∀ cc l, bi.li_i ≠ .Lcond cc l)
    (hstep : evalInstrPMemFk true P (imgInstr slotArr c sa.reg.lpc bi.li_i) s = some t) :
    haltedA c sa = false ∧ LoadSafeAt rsp c sa
      ∧ ∃ sa1, stepA frame c sa s.zf = some (sa1, t.zf)
        ∧ ImgRel frame slotArr base c t sa1 t.zf := by
  have hg : instrGateB frame slotArr c sa.reg.lpc bi.li_i = true := by
    simp only [imgGateB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hgate
    have := hgate.1.1 sa.reg.lpc hlt
    rw [hb] at this
    simpa using this
  unfold instrGateB at hg
  cases hc : icase frame bi.li_i with
  | other => rw [hc] at hg; cases hg
  | cond cc l => exact absurd (icase_cond hc) (hnc _ _)
  | label =>
      obtain ⟨ii, l, hx⟩ := icase_label hc
      have hi : imgInstr slotArr c sa.reg.lpc bi.li_i = (bi.li_i, .reg none) := by
        rw [hx]; rfl
      rw [hi, evalInstrPMemFk_reg, hx, eval_label] at hstep
      cases hstep
      refine ⟨haltedA_of hb (by rw [hx]; simp), loadSafe_of hb (by rw [hx]; simp [normA]),
        sa.setLpc (sa.reg.lpc + 1), ?_, rel_label hphys hrel hb (by rw [hx]; rfl)⟩
      obtain ⟨ii0, li⟩ := bi
      simp only at hx
      subst hx
      simp [stepA, hb]
  | ldx d b idx =>
      rw [hc] at hg
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hg
      obtain ⟨⟨⟨⟨⟨An, hacc⟩, hgd⟩, hd⟩, hidx⟩, hbf⟩ := hg
      obtain ⟨A, n⟩ := An
      obtain ⟨o, ho, hx⟩ := icase_ldx hc
      rw [hx, imgInstr_ldx_of_untagCaret slotArr c _ hacc ho] at hstep
      obtain ⟨hsafe, sa', hst, hr⟩ :=
        rel_ldx hsep hphys (.of_imgGateB hgate) P hrel hb hx hacc hgd hd hidx hbf hstep ho
      refine ⟨haltedA_of hb (by rw [hx]; simp), hsafe, sa', ?_, hr⟩
      have ht : tagAt c sa.reg.lpc bi.li_i = .load 64 0 := by
        rw [hx, tagAt_of_not (bitMovB_of_ne (by simp [JasminLsemCast.movImmStruct?]))]
        simp [tagA, ho]
      rw [stepA_lopn frame hb hx, ← hst, ht]
  | stx d b idx v =>
      rw [hc] at hg
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hg
      obtain ⟨⟨⟨⟨An, hacc⟩, hidx⟩, hbf⟩, hv⟩ := hg
      obtain ⟨A, n⟩ := An
      obtain ⟨o, ho, hx⟩ := icase_stx hc
      rw [hx, imgInstr_stx_of_untagCaret slotArr c _ hacc ho] at hstep
      obtain ⟨sa', hst, hr⟩ :=
        rel_stx hsep hphys (.of_imgGateB hgate) P hrel hb hx hacc hidx hbf hv hstep ho
      refine ⟨haltedA_of hb (by rw [hx]; simp), loadSafe_of hb (by rw [hx]; simp [normA]), sa',
        ?_, hr⟩
      have ht : tagAt c sa.reg.lpc bi.li_i = .store 64 0 := by
        rw [hx, tagAt_of_not (bitMovB_of_ne (by simp [JasminLsemCast.movImmStruct?]))]
        simp [tagA, ho]
      rw [stepA_lopn frame hb hx, ← hst, ht]
  | sload d q =>
      rw [hc] at hg
      have hg' : DecodePrinted.gpOk d = true ∧ faB q = false := by simpa using hg
      have hm := (icase_sload hc).1
      have hsafe := loadSafe_of (rsp := rsp) hb
        (notLoad_of_icase (by intro d' b' idx'; rw [hc]; simp))
      have h3 : bitMovB c sa.reg.lpc bi.li_i = false := bitMovB_of_slotMov hm
      have h4 : bitStore? c sa.reg.lpc bi.li_i = none := bitStore?_of_slotMov hm
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (icase_sload hc).2.2
      have hw : (s.prog.base.reg.lvm q).1 = 64 := by rw [hrel.slots q a ha]
      rw [evalInstrPMemFk_imgInstr_slotMov slotArr c _ _ hm s hw] at hstep
      rcases slotMov?_cases hm with hx | hx <;>
      · rw [hx] at h3
        obtain ⟨sa', hst, hr⟩ := rel_sload hsep hphys P hrel hb hc hg'.1 hg'.2 hstep
        refine ⟨haltedA_of hb (by rw [hx]; simp), hsafe, sa', ?_, hr⟩
        rw [stepA_lopn frame hb hx, ← hst, hx,
          tagAt_reg_of_caret_free (by decide) (by decide) (by decide) h3]
  | sstore q S =>
      rw [hc] at hg
      have hg' : DecodePrinted.gpOk S = true ∧ faB q = false := by simpa using hg
      have hm := (icase_sstore hc).1
      have hsafe := loadSafe_of (rsp := rsp) hb
        (notLoad_of_icase (by intro d' b' idx'; rw [hc]; simp))
      have h3 : bitMovB c sa.reg.lpc bi.li_i = false := bitMovB_of_slotMov hm
      have h4 : bitStore? c sa.reg.lpc bi.li_i = none := bitStore?_of_slotMov hm
      have h5 : cellIdxStore? slotArr c sa.reg.lpc bi.li_i = none := cellIdxStore?_of_slotMov hm
      rcases slotMov?_cases hm with hx | hx <;>
      · have h6 : baseReload? slotArr c sa.reg.lpc bi.li_i = none := by
          rw [hx]
          exact baseReload?_of_frame_none hsep _ _ (icase_sstore hc).2.1
        rw [hx] at h3 h4 h5 h6
        rw [hx, imgInstr_reg_of_caret_free slotArr _ _ (by decide) (by decide) (by decide) h3 h4
          h5 h6, evalInstrPMemFk_reg, ← hx] at hstep
        obtain ⟨sa', hst, hr⟩ := rel_sstore hsep hphys P hrel hb hc hg'.1 hg'.2 hstep
        refine ⟨haltedA_of hb (by rw [hx]; simp), hsafe, sa', ?_, hr⟩
        rw [stepA_lopn frame hb hx, ← hst, hx,
          tagAt_reg_of_caret_free (by decide) (by decide) (by decide) h3]
  | scmp d y q =>
      rw [hc] at hg
      have hn := slotCmp?_eq (icase_scmp hc).1
      obtain ⟨o, ho, hx⟩ := eq_of_normA_lopn hn (by simp [withWidthTag])
      have hsafe := loadSafe_of (rsp := rsp) hb
        (notLoad_of_icase (by intro d' b' idx'; rw [hc]; simp))
      have h3 : bitMovB c sa.reg.lpc (.Lopn [.reg d] o [.reg y, .reg q]) = false :=
        bitMovB_of_ne (by simp [JasminLsemCast.movImmStruct?])
      rw [hx, imgInstr_reg slotArr c _ (by simp [ho]) (by simp [ho]) (by simp [ho, castTagW])
        h3 (bitStore?_of_ne (by simp)) (cellIdxStore?_of_ne slotArr (by simp)) (by simp [ho])
        (by simp [ho]) (baseReload?_of_ne slotArr c _ (by simp)), evalInstrPMemFk_reg, ← hx]
        at hstep
      have hg' : frame y = none ∧ faB q = false := by simpa using hg
      obtain ⟨sa', hst, hr⟩ := rel_scmp hphys P hrel hb hc hg'.1 hg'.2 hstep
      refine ⟨haltedA_of hb (by rw [hx]; simp), hsafe, sa', ?_, hr⟩
      rw [stepA_lopn frame hb hx, ← hst, hx, tagAt_reg (by simp [ho]) (by simp [ho])
        (by simp [ho, castTagW]) h3 (by simp [ho]) (by simp [ho])]
  | zarr b n w =>
      rw [hc] at hg
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hg
      obtain ⟨⟨hacc', rfl⟩, hbf⟩ := hg
      cases hacc : accArr slotArr c sa.reg.lpc b with
      | none => simp [hacc] at hacc'
      | some An =>
        obtain ⟨A, m⟩ := An
        simp only [hacc, beq_iff_eq] at hacc'
        subst hacc'
        obtain ⟨o, ho, hx⟩ := icase_zarr hc
        rw [hx, imgInstr_zeroArr_of_untagCaret slotArr c _ hacc ho] at hstep
        obtain ⟨sa', hst, hr⟩ :=
          rel_zarr hsep hphys (.of_imgGateB hgate) P hrel hb hx hacc hbf hstep ho
        refine ⟨haltedA_of hb (by rw [hx]; simp), loadSafe_of hb (by rw [hx]; simp [normA]), sa',
          ?_, hr⟩
        have ht : tagAt c sa.reg.lpc bi.li_i = .zero 64 n := by
          rw [hx, tagAt_of_not (bitMovB_of_ne (by simp [JasminLsemCast.movImmStruct?]))]
          simp [tagA, ho, zeroTagA]
        rw [stepA_lopn frame hb hx, ← hst, ht]
  | simm d b v j =>
      rw [hc] at hg
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
      obtain ⟨⟨hacc', hbf⟩, hv⟩ := hg
      cases hacc : accArr slotArr c sa.reg.lpc b with
      | none => simp [hacc] at hacc'
      | some An =>
        obtain ⟨A, n⟩ := An
        simp only [hacc, decide_eq_true_eq] at hacc'
        obtain ⟨o, ho, hx⟩ := icase_simm hc
        rw [hx, imgInstr_storeImm_of_untagCaret slotArr c _ hacc ho] at hstep
        obtain ⟨sa', hst, hr⟩ :=
          rel_simm hsep hphys (.of_imgGateB hgate) P hrel hb hx hacc hacc' hbf hv hstep ho
        refine ⟨haltedA_of hb (by rw [hx]; simp), loadSafe_of hb (by rw [hx]; simp [normA]), sa',
          ?_, hr⟩
        have ht : tagAt c sa.reg.lpc bi.li_i = .storeImm 64 (j + 1) := by
          rw [hx, tagAt_of_not (bitMovB_of_ne (by simp [JasminLsemCast.movImmStruct?]))]
          simp [tagA, ho, storeImmTagA]
        rw [stepA_lopn frame hb hx, ← hst, ht]
  | reg =>
      rw [hc] at hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      obtain ⟨⟨hg, h3⟩, h4⟩ := hg
      obtain ⟨ds, o, ss, hx, ho1, ho2, hko, hz1, hz2⟩ := icase_reg_untagCaret hc
      have hsafe := loadSafe_of (rsp := rsp) hb
        (notLoad_of_icase (by intro d' b' idx'; rw [hc]; simp))
      have h5 : cellIdxStore? slotArr c sa.reg.lpc bi.li_i = none :=
        cellIdxStore?_of_regGateB hg
      have h6 : baseReload? slotArr c sa.reg.lpc bi.li_i = none :=
        baseReload?_of_regGateB hsep hg
      rw [hx] at h3 h4 h5 h6
      rw [hx, imgInstr_reg slotArr _ _ ho1 ho2 hko h3 (bitStore?_of_bitStoreB h4) h5 hz1 hz2 h6,
        evalInstrPMemFk_reg, ← hx] at hstep
      obtain ⟨sa', hst, hr⟩ := rel_reg hsep hphys (.of_imgGateB hgate) P hrel hb hc hg hstep
      refine ⟨haltedA_of hb (by rw [hx]; simp), hsafe, sa', ?_, hr⟩
      rw [stepA_lopn frame hb hx, ← hst, hx, tagAt_reg ho1 ho2 hko h3 hz1 hz2]

/-! ## 3. The run of a straight body with cells -/

open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (RunSafe)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (redW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (SafeW WideSafeAt
  CellSafeAt bitSrc bitSrc_spec)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (Disjoint8)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (lsemFuelMemFk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV (findInstrMem_single)
open CatCrypt.Crypto.SecureCompilation.X86Backend.AllocCheck.LcmdCFG (evalInstrPMemF_next)

/-- **The cell accesses of a body have their arrays and frame words**: the base register of
    each cell access other than an indexed store through a cell (`cellIdxStore?` on the cell
    body) is reloaded from the slot of an array `A` (`accArr`) and has no frame word, the cell
    name `memName A off` has the frame word `base A + off`, a loaded word is disjoint from the
    red-zone word, a stored register has no frame word, and the base register is a
    general-purpose name. An indexed store through a cell is its own frame-word move
    (`cellMove_of_cellIdxStore`). -/
structure CellFrames (frame : String → Option (BitVec 64))
    (slotArr : String → Option (String × Nat)) (base : String → BitVec 64) (rsp : BitVec 64)
    (body : Lcmd) : Prop where
  ld : ∀ k bi D B off, body[k]? = some bi → cellA? bi.li_i = some (.ld D B off) →
    ∃ A n, accArr slotArr body k B = some (A, n) ∧ frame B = none
      ∧ frame (memName A off) = some (base A + BitVec.ofNat 64 off)
      ∧ Disjoint8 (redW rsp) (base A + BitVec.ofNat 64 off)
  st : ∀ k bi B off S, body[k]? = some bi → cellA? bi.li_i = some (.st B off S) →
    cellIdxStore? slotArr (cellBody slotArr body) k bi.li_i = none →
    ∃ A n, accArr slotArr body k B = some (A, n) ∧ frame B = none ∧ frame S = none
      ∧ frame (memName A off) = some (base A + BitVec.ofNat 64 off)
  ldGp : ∀ (k : Nat) (bi : Linstr) D B off, body[k]? = some bi →
    cellA? bi.li_i = some (.ld D B off) → DecodePrinted.gpOk B = true
  stGp : ∀ (k : Nat) (bi : Linstr) B off S, body[k]? = some bi →
    cellA? bi.li_i = some (.st B off S) →
    cellIdxStore? slotArr (cellBody slotArr body) k bi.li_i = none → DecodePrinted.gpOk B = true

/-- **One step of a straight body with cells through its cell body.** -/
theorem cell_step {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    (hphys : JasminLsemAddrImage.physImgB slotArr (cellBody slotArr body) = true)
    (hgate : imgGateB frame slotArr (cellBody slotArr body) = true)
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base rsp body)
    (hnc : ∀ (k : Nat) (bi : Linstr), body[k]? = some bi → ∀ cc l, bi.li_i ≠ .Lcond cc l)
    (P : LprogM) {s t : LstateMF} {sa : LstateA}
    (hrel : ImgRel frame slotArr base (cellBody slotArr body) s sa s.zf) {bi : Linstr}
    (hb : (cellBody slotArr body)[sa.reg.lpc]? = some bi)
    (hlt : sa.reg.lpc < (cellBody slotArr body).length - 1)
    (hstep : evalInstrPMemFk true P
      (imgInstr slotArr (cellBody slotArr body) sa.reg.lpc bi.li_i) s = some t) :
    haltedA body sa = false ∧ SafeW rsp body sa
      ∧ ∃ sa1, stepA frame body sa s.zf = some (sa1, t.zf)
        ∧ ImgRel frame slotArr base (cellBody slotArr body) t sa1 t.zf := by
  rw [cellBody_getElem?] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hnc' : ∀ cc l, (cellMove slotArr body sa.reg.lpc b0).li_i ≠ .Lcond cc l := by
    intro cc l he
    unfold cellMove at he
    split at he
    · split at he
      · cases he
      · exact hnc _ _ hb0 cc l he
    · split at he
      · cases he
      · exact hnc _ _ hb0 cc l he
    · exact hnc _ _ hb0 cc l he
  have hbC : (cellBody slotArr body)[sa.reg.lpc]? = some (cellMove slotArr body sa.reg.lpc b0) := by
    rw [cellBody_getElem?, hb0]; rfl
  obtain ⟨hh, hsafe, sa1, hst, hr⟩ :=
    img_stepStraight hsep hphys hgate P hrel hbC hlt hnc' hstep
  have hwide : WideSafeAt body sa := by
    intro ii ds o ss _ r _ hr _ _
    exact hrel.wid r hr
  refine ⟨by rw [← haltedA_cellBody slotArr]; exact hh, ⟨(loadSafeAt_cellBody slotArr rsp body sa).mp hsafe,
    hwide, ?_⟩, sa1, ?_, hr⟩
  · intro ii x D B off p hbi hc hp
    rw [hb0] at hbi
    cases hbi
    obtain ⟨A, m, hacc, hBf, -, hred⟩ := hF.ld _ _ D B off hb0 hc
    obtain ⟨q, -, hpA⟩ := ptr_of_reload hsep (.of_imgGateB hgate) hrel
      (accArr_cellBody hN (hasPrefix_gpName (hF.ldGp _ _ D B off hb0 hc)) hacc) hBf
    rw [hp] at hpA
    cases hpA
    exact hred
  · cases hc : cellA? b0.li_i with
    | none =>
        have he : stepA frame body sa s.zf = stepA frame (cellBody slotArr body) sa s.zf := by
          unfold stepA
          rw [hbC, hb0, cellMove_of_none hc]
          obtain ⟨ii, li⟩ := b0
          cases li with
          | Lcond c l =>
              exact absurd rfl (hnc _ _ hb0 c l)
          | _ => simp only [tagAt_cellBody]
        rw [he]
        exact hst
    | some op =>
        cases op with
        | ld D B off =>
            obtain ⟨A, m, hacc, hBf, hfr, -⟩ := hF.ld _ _ D B off hb0 hc
            obtain ⟨q, -, hpA⟩ := ptr_of_reload hsep (.of_imgGateB hgate) hrel
              (accArr_cellBody hN (hasPrefix_gpName (hF.ldGp _ _ D B off hb0 hc)) hacc) hBf
            rw [stepA_cellBody_ld hb0 hc hacc hpA hfr]
            exact hst
        | st B off S =>
            cases hw : cellIdxStore? slotArr (cellBody slotArr body) sa.reg.lpc b0.li_i with
            | some p =>
                rw [stepA_cellBody_of_fix hb0 (cellMove_of_cellIdxStore hw) (hnc _ _ hb0)]
                exact hst
            | none =>
                obtain ⟨A, m, hacc, hBf, hSf, hfr⟩ := hF.st _ _ B off S hb0 hc hw
                obtain ⟨q, -, hpA⟩ := ptr_of_reload hsep (.of_imgGateB hgate) hrel
                  (accArr_cellBody hN (hasPrefix_gpName (hF.stGp _ _ B off S hb0 hc hw)) hacc)
                  hBf
                rw [stepA_cellBody_st hb0 hc hacc hpA hfr hSf]
                exact hst
        | lea D B off =>
            rw [stepA_cellBody_of_fix hb0 (cellMove_of_lea hc) (hnc _ _ hb0)]
            exact hst

/-- **The image of the cell body simulated on the body.** For a straight body (no
    conditional branch) whose cell body passes the gate `imgGateB` and the class `physImgB`,
    whose cell moves name no array slot and whose cell accesses have their frame words, at a
    separation `ImgSep`: every halting checked run of the image of the cell body from a state
    related to an address state is matched by a halting run of the address machine on the
    body itself, whose final state is related to the final state of the image, and which is
    safe in the sense of `DecodePrintedAddrW.SafeW`. -/
theorem image_addr_simB {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    (hphys : JasminLsemAddrImage.physImgB slotArr (cellBody slotArr body) = true)
    (hgate : imgGateB frame slotArr (cellBody slotArr body) = true)
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base rsp body)
    (hnc : ∀ (k : Nat) (bi : Linstr), body[k]? = some bi → ∀ cc l, bi.li_i ≠ .Lcond cc l)
    (fn : String) :
    ∀ (fuel : Nat) (s t : LstateMF) (sa : LstateA) (zf : Bool), s.prog.lfn = fn →
      ImgRel frame slotArr base (cellBody slotArr body) s sa zf →
      lsemFuelMemFk true (singletonProgM fn (JasminLsemAddrImage.virtImg slotArr
        (cellBody slotArr body))) fuel s = some t →
      ∃ fuel' sa' zf', runA frame body fuel' sa zf = some (sa', zf')
        ∧ ImgRel frame slotArr base (cellBody slotArr body) t sa' zf'
        ∧ RunSafe frame body (SafeW rsp body) fuel' sa zf := by
  intro fuel
  induction fuel with
  | zero =>
      intro s t sa zf hfn hrel hrun
      cases hf : JasminLsemMemLoop.findInstrMem (singletonProgM fn
          (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))) s.prog with
      | some _ => simp [lsemFuelMemFk, hf] at hrun
      | none =>
          simp only [lsemFuelMemFk, hf, Option.some.injEq] at hrun
          subst hrun
          have hh := haltedA_of_img (.of_imgGateB hgate) fn hfn hrel.pc hf
          rw [haltedA_cellBody] at hh
          exact ⟨0, sa, zf, runA_halt frame body 0 sa zf hh, hrel, trivial⟩
  | succ f ih =>
      intro s t sa zf hfn hrel hrun
      cases hf : JasminLsemMemLoop.findInstrMem (singletonProgM fn
          (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))) s.prog with
      | none =>
          simp only [lsemFuelMemFk, hf, Option.some.injEq] at hrun
          subst hrun
          have hh := haltedA_of_img (.of_imgGateB hgate) fn hfn hrel.pc hf
          rw [haltedA_cellBody] at hh
          exact ⟨0, sa, zf, runA_halt frame body 0 sa zf hh, hrel, trivial⟩
      | some i =>
          simp only [lsemFuelMemFk, hf] at hrun
          cases he : evalInstrPMemFk true (singletonProgM fn
              (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))) i s with
          | none => rw [he] at hrun; cases hrun
          | some s1 =>
              rw [he] at hrun
              have hlfn : s1.prog.lfn = fn :=
                (evalInstrPMemF_next _ i s s1 (JasminLsemMemChecked.evalInstrPMemF_of_k he)).1.trans
                  hfn
              have hz := hrel.zf
              subst hz
              rw [findInstrMem_single hfn, JasminLsemAddrImage.virtImg_getElem?, ← hrel.pc,
                List.getElem?_dropLast] at hf
              split at hf
              case isFalse => cases hf
              rename_i hlt
              obtain ⟨bi, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
              obtain ⟨hh, hsafe, sa1, hst, hr⟩ :=
                cell_step hsep hphys hgate hN hF hnc _ hrel hb hlt he
              obtain ⟨f', sa', zf', hr', hrel', hsafe'⟩ := ih s1 t sa1 s1.zf hlfn hr hrun
              refine ⟨f' + 1, sa', zf', ?_, hrel', hsafe, fun s' zf'' hs' => ?_⟩
              · rw [runA_step frame body f' sa s.zf hh, hst]
                exact hr'
              · rw [hst] at hs'
                cases hs'
                exact hsafe'

/-! ## 3b. The run of a straight body with cells and carry chains -/

open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW (ImgRelW imgGateBW img_stepW
  ptr_of_reloadW haltedA_of_imgW wideSafe_of_gateW)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrCongr (readsI srcNames cellBase
  readsRdx rdxShape)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (carryIns classifyK
  narrowStep narrowIn narrowIn_zero narrowIn_succ narrowSrc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHiAbi (width_of_getW)

/-- A cell access and its frame-word move are no width-carrying casts. -/
theorem classifyK_cellMove (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (i : Linstr) : classifyK (cellMove slotArr body k i).li_i = classifyK i.li_i := by
  cases hca : cellA? i.li_i with
  | none => rw [cellMove_of_none hca]
  | some op =>
    obtain ⟨d, o, n, hx, ho⟩ := cellA_some hca
    have h0 : classifyK i.li_i = none := by
      rw [hx]
      cases hw : castTagW o with
      | none => simp [classifyK, hw]
      | some w =>
        rw [LprogAsmPrinter.untagCaret_of_caret_free (castTagW_caret_free hw)] at ho
        rcases ho with rfl | rfl | rfl | rfl <;> simp [castTagW] at hw
    have hm : ∀ a b : String, classifyK (.Lopn [.reg a] "MOVQ" [.reg b]) = none := fun a b => by
      simp [classifyK, show LprogBytes.castMovBits "MOVQ" = none from by decide]
    rw [h0]
    unfold cellMove
    rw [hca]
    cases op <;> simp only <;> (try split) <;> first | exact h0 | exact hm _ _

/-- The cast width analysis of the cell body is that of the body. -/
theorem narrowIn_cellBody (slotArr : String → Option (String × Nat)) (body : Lcmd) :
    ∀ k, narrowIn (cellBody slotArr body) k = narrowIn body k
  | 0 => by rw [narrowIn_zero, narrowIn_zero]
  | k + 1 => by
    cases hb : body[k]? with
    | none =>
      have hl : body.length ≤ k := by simpa using hb
      have h1 : narrowIn body (k + 1) = narrowIn body k := by
        unfold narrowIn
        rw [List.take_of_length_le (by omega), List.take_of_length_le hl]
      have h2 : narrowIn (cellBody slotArr body) (k + 1) = narrowIn (cellBody slotArr body) k := by
        unfold narrowIn
        rw [List.take_of_length_le (by rw [cellBody_length]; omega),
          List.take_of_length_le (by rw [cellBody_length]; exact hl)]
      rw [h1, h2, narrowIn_cellBody slotArr body k]
    | some bi =>
      have hc : (cellBody slotArr body)[k]? = some (cellMove slotArr body k bi) := by
        rw [cellBody_getElem?, hb]; rfl
      rw [narrowIn_succ hb, narrowIn_succ hc, narrowIn_cellBody slotArr body k]
      simp only [narrowStep, classifyK_cellMove]

/-- The cast source with an entry of the cast width analysis at a position of the cell body
    is that of the body. -/
theorem narrowSrc_cellBody (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) :
    narrowSrc (cellBody slotArr body) k = narrowSrc body k := by
  unfold narrowSrc
  rw [cellBody_getElem?]
  cases body[k]? <;>
    simp only [Option.map_none, Option.map_some, classifyK_cellMove, narrowIn_cellBody]

/-- **The width safety of a body from that of its cell body.** At a relation of the image
    simulation with carry chains on the cell body that passes the positionwise gate
    `ImgGateW` at a position outside its exempt set, the body is width safe: the names a cell
    access reads beyond its frame-word move are the base register, which holds an array
    pointer, and the cell name, which is no general-purpose name. -/
theorem wideSafe_cellBodyW {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} {X : Nat → Prop} (hsep : ImgSep frame slotArr base rsp)
    (hG : ImageAddrSimW.ImgGateW frame slotArr (cellBody slotArr body) X)
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base rsp body)
    {s : LstateMF} {sa : LstateA} {zf : Bool}
    (hrel : ImgRelW frame slotArr base (cellBody slotArr body) s sa zf) (hX : ¬ X sa.reg.lpc) :
    WideSafeAt body sa := by
  have hW := hG.wideSafe_of_gateW hrel hX
  intro ii ds o ss hb r hr hg hc hn
  have hnN : r ∉ narrowSrc (cellBody slotArr body) sa.reg.lpc := by
    rw [narrowSrc_cellBody]; exact fun h => hn (List.mem_append_left _ h)
  have hnB : r ∉ bitSrc body sa := fun h => hn (List.mem_append_right _ h)
  have hn' : r ∉ bitSrc (cellBody slotArr body) sa →
      r ∉ narrowSrc (cellBody slotArr body) sa.reg.lpc ++ bitSrc (cellBody slotArr body) sa :=
    fun h1 h => (List.mem_append.mp h).elim hnN h1
  have hsame : (cellBody slotArr body)[sa.reg.lpc]? = some ⟨ii, .Lopn ds o ss⟩ →
      r ∉ bitSrc (cellBody slotArr body) sa := by
    intro hbC h
    obtain ⟨i, q, b, hi, hm, hgq, hpq, hb1⟩ := bitSrc_spec h
    rw [hbC] at hi
    cases hi
    apply hnB
    unfold bitSrc
    rw [hb]
    simp only
    rw [hm]
    rcases hgq with hgq | hgq <;> simp [hgq, hpq, hb1]
  have hbC := cellBody_getElem? slotArr body sa.reg.lpc
  rw [hb, Option.map_some] at hbC
  cases hca : cellA? (LinstrR.Lopn ds o ss) with
  | none =>
      rw [cellMove_of_none (i := ⟨ii, .Lopn ds o ss⟩) hca] at hbC
      exact hW ii ds o ss hbC r hr hg hc (hn' (hsame hbC))
  | some op =>
      cases op with
      | ld D B off =>
          obtain ⟨_, n, hx, -, hn⟩ := cellA_ld hca
          obtain ⟨A, m, hacc, hBf, -, -⟩ := hF.ld _ _ D B off hb hca
          have hmv : cellMove slotArr body sa.reg.lpc ⟨ii, .Lopn ds o ss⟩
              = ⟨ii, .Lopn [.reg D] "MOVQ" [.reg (memName A off)]⟩ := by
            simp only [cellMove, hca, hacc]
          rw [hmv] at hbC
          have hn' := hn' (by
            intro h
            obtain ⟨i, q, b, hi, hm, -, -, -⟩ := bitSrc_spec h
            rw [hbC] at hi
            cases hi
            simp [slotMov?] at hm
            obtain ⟨-, hr'⟩ := hm
            subst hr'
            have h0 := hasPrefix_of_gpOk hg
            rw [hasPrefix_memName] at h0
            cases h0)
          have hW' := hW ii _ _ _ hbC r
          have hcar : r ∉ carryIns (.Lopn [.reg D] "MOVQ" [.reg (memName A off)]) := by
            simp [carryIns]
          simp only [hx] at hr
          rcases hr with h | h | h | h
          · exact hW' (Or.inl h) hg hcar hn'
          · simp [readsRdx, rdxShape] at h
          · simp only [List.flatMap_cons, List.flatMap_nil, srcNames, List.append_nil,
              List.mem_singleton] at h
            subst h
            rw [DecodePrintedAddr.cellParts?_gp hg] at hn
            cases hn
          · obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp h
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
              or_false] at ha
            rcases ha with rfl | rfl
            · exact hW' (Or.inr (Or.inr (Or.inr (List.mem_filterMap.mpr
                ⟨.reg D, by simp, hab⟩)))) hg hcar hn'
            · simp only [cellBase, hn, Option.map_some, Option.some.injEq] at hab
              subst hab
              obtain ⟨q, -, hp⟩ := ImageAddrSimW.ImgGateW.ptr_of_reloadW hsep hG hrel
                (accArr_cellBody hN (hasPrefix_gpName (hF.ldGp _ _ D B off hb hca)) hacc) hBf
              exact width_of_getW hp
      | st B off S =>
        cases hw : cellIdxStore? slotArr (cellBody slotArr body) sa.reg.lpc (.Lopn ds o ss) with
        | some p =>
          rw [cellMove_of_cellIdxStore (i := ⟨ii, .Lopn ds o ss⟩) hw] at hbC
          exact hW ii ds o ss hbC r hr hg hc (hn' (hsame hbC))
        | none =>
          obtain ⟨_, n, hx, -, hn⟩ := cellA_st hca
          obtain ⟨A, m, hacc, hBf, -, -⟩ := hF.st _ _ B off S hb hca hw
          have hmv : cellMove slotArr body sa.reg.lpc ⟨ii, .Lopn ds o ss⟩
              = ⟨ii, .Lopn [.reg (memName A off)] "MOVQ" [.reg S]⟩ := by
            simp only [cellMove, hca, hacc]
          rw [hmv] at hbC
          have hn' := hn' (by
            intro h
            obtain ⟨i, q, b, hi, hm, -, hpq, -⟩ := bitSrc_spec h
            rw [hbC] at hi
            cases hi
            simp [slotMov?] at hm
            obtain ⟨hq', -⟩ := hm
            subst hq'
            rw [hasPrefix_memName] at hpq
            cases hpq)
          have hW' := hW ii _ _ _ hbC r
          have hcar : r ∉ carryIns (.Lopn [.reg (memName A off)] "MOVQ" [.reg S]) := by
            simp [carryIns]
          simp only [hx] at hr
          rcases hr with h | h | h | h
          · exact hW' (Or.inl h) hg hcar hn'
          · simp [readsRdx, rdxShape] at h
          · exact hW' (Or.inr (Or.inr (Or.inl h))) hg hcar hn'
          · obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp h
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
              or_false] at ha
            rcases ha with rfl | rfl
            · simp only [cellBase, hn, Option.map_some, Option.some.injEq] at hab
              subst hab
              obtain ⟨q, -, hp⟩ := ImageAddrSimW.ImgGateW.ptr_of_reloadW hsep hG hrel
                (accArr_cellBody hN (hasPrefix_gpName (hF.stGp _ _ B off S hb hca hw)) hacc) hBf
              exact width_of_getW hp
            · exact hW' (Or.inr (Or.inr (Or.inr (List.mem_filterMap.mpr
                ⟨.reg S, by simp, hab⟩)))) hg hcar hn'
      | lea D B off =>
          rw [cellMove_of_lea (i := ⟨ii, .Lopn ds o ss⟩) hca] at hbC
          exact hW ii ds o ss hbC r hr hg hc (hn' (hsame hbC))

/-- **The width safety of a body from that of its cell body**, at a cell body that passes
    `imgGateBW`: `wideSafe_cellBodyW` with no exempt position. -/
theorem wideSafe_cellBody {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    (hgate : imgGateBW frame slotArr (cellBody slotArr body) = true)
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base rsp body)
    {s : LstateMF} {sa : LstateA} {zf : Bool}
    (hrel : ImgRelW frame slotArr base (cellBody slotArr body) s sa zf) :
    WideSafeAt body sa :=
  wideSafe_cellBodyW hsep (.of_imgGateBW hgate) hN hF hrel not_false

/-- **One step of a straight body with cells and carry chains through its cell body.** -/
theorem cell_stepW {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    (hphys : JasminLsemAddrImage.physImgB slotArr (cellBody slotArr body) = true)
    (hgate : imgGateBW frame slotArr (cellBody slotArr body) = true)
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base rsp body)
    (hnc : ∀ (k : Nat) (bi : Linstr), body[k]? = some bi → ∀ cc l, bi.li_i ≠ .Lcond cc l)
    (P : LprogM) {s t : LstateMF} {sa : LstateA}
    (hrel : ImgRelW frame slotArr base (cellBody slotArr body) s sa s.zf) {bi : Linstr}
    (hb : (cellBody slotArr body)[sa.reg.lpc]? = some bi)
    (hlt : sa.reg.lpc < (cellBody slotArr body).length - 1)
    (hstep : evalInstrPMemFk true P
      (imgInstr slotArr (cellBody slotArr body) sa.reg.lpc bi.li_i) s = some t) :
    haltedA body sa = false ∧ SafeW rsp body sa
      ∧ ∃ sa1, stepA frame body sa s.zf = some (sa1, t.zf)
        ∧ ImgRelW frame slotArr base (cellBody slotArr body) t sa1 t.zf := by
  have hwide := wideSafe_cellBody hsep hgate hN hF hrel
  rw [cellBody_getElem?] at hb
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  have hnc' : ∀ cc l, (cellMove slotArr body sa.reg.lpc b0).li_i ≠ .Lcond cc l := by
    intro cc l he
    unfold cellMove at he
    split at he
    · split at he
      · cases he
      · exact hnc _ _ hb0 cc l he
    · split at he
      · cases he
      · exact hnc _ _ hb0 cc l he
    · exact hnc _ _ hb0 cc l he
  have hbC : (cellBody slotArr body)[sa.reg.lpc]? = some (cellMove slotArr body sa.reg.lpc b0) := by
    rw [cellBody_getElem?, hb0]; rfl
  obtain ⟨hh, hsafe, sa1, hst, hr⟩ :=
    img_stepW hsep hphys hgate P hrel hbC hlt hnc' hstep
  refine ⟨by rw [← haltedA_cellBody slotArr]; exact hh, ⟨(loadSafeAt_cellBody slotArr rsp body sa).mp hsafe,
    hwide, ?_⟩, sa1, ?_, hr⟩
  · intro ii x D B off p hbi hc hp
    rw [hb0] at hbi
    cases hbi
    obtain ⟨A, m, hacc, hBf, -, hred⟩ := hF.ld _ _ D B off hb0 hc
    obtain ⟨q, -, hpA⟩ := ptr_of_reloadW hsep hgate hrel
      (accArr_cellBody hN (hasPrefix_gpName (hF.ldGp _ _ D B off hb0 hc)) hacc) hBf
    rw [hp] at hpA
    cases hpA
    exact hred
  · cases hc : cellA? b0.li_i with
    | none =>
        have he : stepA frame body sa s.zf = stepA frame (cellBody slotArr body) sa s.zf := by
          unfold stepA
          rw [hbC, hb0, cellMove_of_none hc]
          obtain ⟨ii, li⟩ := b0
          cases li with
          | Lcond c l =>
              exact absurd rfl (hnc _ _ hb0 c l)
          | _ => simp only [tagAt_cellBody]
        rw [he]
        exact hst
    | some op =>
        cases op with
        | ld D B off =>
            obtain ⟨A, m, hacc, hBf, hfr, -⟩ := hF.ld _ _ D B off hb0 hc
            obtain ⟨q, -, hpA⟩ := ptr_of_reloadW hsep hgate hrel
              (accArr_cellBody hN (hasPrefix_gpName (hF.ldGp _ _ D B off hb0 hc)) hacc) hBf
            rw [stepA_cellBody_ld hb0 hc hacc hpA hfr]
            exact hst
        | st B off S =>
            cases hw : cellIdxStore? slotArr (cellBody slotArr body) sa.reg.lpc b0.li_i with
            | some p =>
                rw [stepA_cellBody_of_fix hb0 (cellMove_of_cellIdxStore hw) (hnc _ _ hb0)]
                exact hst
            | none =>
                obtain ⟨A, m, hacc, hBf, hSf, hfr⟩ := hF.st _ _ B off S hb0 hc hw
                obtain ⟨q, -, hpA⟩ := ptr_of_reloadW hsep hgate hrel
                  (accArr_cellBody hN (hasPrefix_gpName (hF.stGp _ _ B off S hb0 hc hw)) hacc)
                  hBf
                rw [stepA_cellBody_st hb0 hc hacc hpA hfr hSf]
                exact hst
        | lea D B off =>
            rw [stepA_cellBody_of_fix hb0 (cellMove_of_lea hc) (hnc _ _ hb0)]
            exact hst

/-- **The image of the cell body simulated on the body, with carry chains.**
    `image_addr_simB` at the relation `ImgRelW` and the gate `imgGateBW`, which admit one-bit
    carries in general-purpose names. -/
theorem image_addr_simBW {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp)
    (hphys : JasminLsemAddrImage.physImgB slotArr (cellBody slotArr body) = true)
    (hgate : imgGateBW frame slotArr (cellBody slotArr body) = true)
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base rsp body)
    (hnc : ∀ (k : Nat) (bi : Linstr), body[k]? = some bi → ∀ cc l, bi.li_i ≠ .Lcond cc l)
    (fn : String) :
    ∀ (fuel : Nat) (s t : LstateMF) (sa : LstateA) (zf : Bool), s.prog.lfn = fn →
      ImgRelW frame slotArr base (cellBody slotArr body) s sa zf →
      lsemFuelMemFk true (singletonProgM fn (JasminLsemAddrImage.virtImg slotArr
        (cellBody slotArr body))) fuel s = some t →
      ∃ fuel' sa' zf', runA frame body fuel' sa zf = some (sa', zf')
        ∧ ImgRelW frame slotArr base (cellBody slotArr body) t sa' zf'
        ∧ RunSafe frame body (SafeW rsp body) fuel' sa zf := by
  intro fuel
  induction fuel with
  | zero =>
      intro s t sa zf hfn hrel hrun
      cases hf : JasminLsemMemLoop.findInstrMem (singletonProgM fn
          (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))) s.prog with
      | some _ => simp [lsemFuelMemFk, hf] at hrun
      | none =>
          simp only [lsemFuelMemFk, hf, Option.some.injEq] at hrun
          subst hrun
          have hh := haltedA_of_imgW hgate fn hfn hrel.pc hf
          rw [haltedA_cellBody] at hh
          exact ⟨0, sa, zf, runA_halt frame body 0 sa zf hh, hrel, trivial⟩
  | succ f ih =>
      intro s t sa zf hfn hrel hrun
      cases hf : JasminLsemMemLoop.findInstrMem (singletonProgM fn
          (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))) s.prog with
      | none =>
          simp only [lsemFuelMemFk, hf, Option.some.injEq] at hrun
          subst hrun
          have hh := haltedA_of_imgW hgate fn hfn hrel.pc hf
          rw [haltedA_cellBody] at hh
          exact ⟨0, sa, zf, runA_halt frame body 0 sa zf hh, hrel, trivial⟩
      | some i =>
          simp only [lsemFuelMemFk, hf] at hrun
          cases he : evalInstrPMemFk true (singletonProgM fn
              (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))) i s with
          | none => rw [he] at hrun; cases hrun
          | some s1 =>
              rw [he] at hrun
              have hlfn : s1.prog.lfn = fn :=
                (evalInstrPMemF_next _ i s s1 (JasminLsemMemChecked.evalInstrPMemF_of_k he)).1.trans
                  hfn
              have hz := hrel.zf
              subst hz
              rw [findInstrMem_single hfn, JasminLsemAddrImage.virtImg_getElem?, ← hrel.pc,
                List.getElem?_dropLast] at hf
              split at hf
              case isFalse => cases hf
              rename_i hlt
              obtain ⟨bi, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
              obtain ⟨hh, hsafe, sa1, hst, hr⟩ :=
                cell_stepW hsep hphys hgate hN hF hnc _ hrel hb hlt he
              obtain ⟨f', sa', zf', hr', hrel', hsafe'⟩ := ih s1 t sa1 s1.zf hlfn hr hrun
              refine ⟨f' + 1, sa', zf', ?_, hrel', hsafe, fun s' zf'' hs' => ?_⟩
              · rw [runA_step frame body f' sa s.zf hh, hst]
                exact hr'
              · rw [hst] at hs'
                cases hs'
                exact hsafe'

/-! ## 4. A virtual body on the decoded bytes of a body with cells -/

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked
  (RunIdxOk lsemFuelMemFk_of_runIdxOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTVChecked
  (ownedCheckMC ownedCheckMC_sound)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (printedAddrWB
  printedAddr_simW_noCall)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (frameP read64_eq_of_agree)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (frameRsp)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (Params decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes (encodeLfundefBytes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts HaltsNoCall
  halts_of_haltsNoCall)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (runA_congr runSafe_congr)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (lsemFuelMemF)

/-- **A virtual body on the decoded bytes of a straight body with cells.** Let the register
    allocation checker accept a virtual body `B` against the image of the cell body, with the
    observed names `outs`, and let the body pass the W class of printed bodies and the cell
    body the class `physImgB` and the gate `imgGateB` or the gate with carry chains
    `imgGateBW` with no observed name in the width analysis at the return (`retOutsB`), at a
    frame map that agrees with the stack frame on the names of the body. A halting run of `B` from a state related to an address state corresponding to the
    machine state `sa` is matched by a halting run of the decoded bytes of the body from
    `sa`, at the end of which every observed name with a frame word outside the red-zone
    word holds the machine word at that frame word. The halting run makes no call. -/
theorem virt_bytesC_noCall {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {body : Lcmd}
    {sa : AState} {outs : List String} {B : List LinstrRM}
    (hck : ownedCheckMC outs B (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))
      = true)
    (hpr : printedAddrWB body = true)
    (hphys : JasminLsemAddrImage.physImgB slotArr (cellBody slotArr body) = true)
    (hgate : (imgGateB frame slotArr (cellBody slotArr body)
      || (imgGateBW frame slotArr (cellBody slotArr body)
        && ImageAddrSimW.retOutsB frame (cellBody slotArr body) outs)) = true)
    (hsep : ImgSep frame slotArr base (frameRsp body sa))
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base (frameRsp body sa) body)
    (hnc : ∀ (k : Nat) (bi : Linstr), body[k]? = some bi → ∀ cc l, bi.li_i ≠ .Lcond cc l)
    (hfr : ∀ q ∈ ImageAddrFrame.bodyNamesI body,
      frame q = frameP (Params.ofBody body) (frameRsp body sa) q)
    (fn : String) (b t : LstateMF) (hfn : b.prog.lfn = fn) (hbpc : b.prog.base.reg.lpc = 0)
    (s : LstateA) (zf : Bool)
    (hrel : ImgRel frame slotArr base (cellBody slotArr body) b s zf)
    (hpc : s.reg.lpc = 0)
    (hent : ∀ R, DecodePrinted.gpOk R = true → s.reg.getW R 64 = some (sa.regs (DecodePrinted.phys R)))
    (hmem : s.mem = sa.mem) (fuel : Nat)
    (hrun : lsemFuelMemF (singletonProgM fn B) fuel b = some t)
    (hok : RunIdxOk (singletonProgM fn B) fuel b) (hofa : ∀ r ∈ outs, faB r = false) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ HaltsNoCall aMachine prog 0 sa sa'
      ∧ ∀ r a, r ∈ outs → frame r = some a → Disjoint8 (redW (frameRsp body sa)) a →
        t.prog.base.reg.lvm r = ⟨64, read64 sa'.mem a⟩ := by
  have hck' := lsemFuelMemFk_of_runIdxOk true _ fuel b t hrun hok
  obtain ⟨f', t', hr', hobs⟩ := ownedCheckMC_sound hck fn b t hfn hbpc fuel hck'
  have hsim : ∃ fA sA zA, runA frame body fA s zf = some (sA, zA)
      ∧ (∀ q a, q ∈ outs → frame q = some a → t'.prog.base.reg.lvm q = ⟨64, read64 sA.mem a⟩)
      ∧ RunSafe frame body (SafeW (frameRsp body sa) body) fA s zf := by
    rcases Bool.or_eq_true_iff.mp hgate with hg | hg
    · obtain ⟨fA, sA, zA, h1, h2, h3⟩ :=
        image_addr_simB hsep hphys hg hN hF hnc fn f' b t' s zf hfn hrel hr'
      exact ⟨fA, sA, zA, h1, fun q a hq ha => by
        rw [← frameVal_of_not_fa (hofa q hq)]; exact h2.slots q a ha, h3⟩
    · obtain ⟨hg, hro⟩ := Bool.and_eq_true_iff.mp hg
      obtain ⟨fA, sA, zA, h1, h2, h3⟩ :=
        image_addr_simBW hsep hphys hg hN hF hnc fn f' b t' s zf hfn
          (ImageAddrSimW.imgRelW_of hrel) hr'
      have hh : haltedA (cellBody slotArr body) sA = true := by
        rw [haltedA_cellBody]
        exact JasminLsemAddrRun.haltedA_of_runA frame body fA s zf (sA, zA) h1
      exact ⟨fA, sA, zA, h1, fun q a hq ha => by
        rw [← frameVal_of_not_fa (hofa q hq)]
        exact (h2.slots q a ha).word (ImageAddrSimW.not_mem_oneBitAt_of_halted hg hh
          (ImageAddrSimW.not_mem_of_retOutsB hro hq)), h3⟩
  obtain ⟨fA, sA, zA, hrA, hslots, hsafe⟩ := hsim
  rw [runA_congr hfr] at hrA
  rw [runSafe_congr hfr] at hsafe
  obtain ⟨prog, sa', hdec, hh, -, -, hm'⟩ :=
    printedAddr_simW_noCall body hpr sa s zf hpc (fun R hR => Or.inl (hent R hR)) hmem fA
      (sA, zA) hrA hsafe
  refine ⟨prog, sa', hdec, hh, fun r a hr ha hd => ?_⟩
  rw [← hobs.1 r hr, hslots r a hr ha, read64_eq_of_agree hm' hd]

/-- **A virtual body on the decoded bytes of a straight body with cells.** The statement of
    `virt_bytesC_noCall` with the halting run as a halting run through calls
    (`halts_of_haltsNoCall`). -/
theorem virt_bytesC {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {body : Lcmd}
    {sa : AState} {outs : List String} {B : List LinstrRM}
    (hck : ownedCheckMC outs B (JasminLsemAddrImage.virtImg slotArr (cellBody slotArr body))
      = true)
    (hpr : printedAddrWB body = true)
    (hphys : JasminLsemAddrImage.physImgB slotArr (cellBody slotArr body) = true)
    (hgate : (imgGateB frame slotArr (cellBody slotArr body)
      || (imgGateBW frame slotArr (cellBody slotArr body)
        && ImageAddrSimW.retOutsB frame (cellBody slotArr body) outs)) = true)
    (hsep : ImgSep frame slotArr base (frameRsp body sa))
    (hN : CellNoSlot slotArr body) (hF : CellFrames frame slotArr base (frameRsp body sa) body)
    (hnc : ∀ (k : Nat) (bi : Linstr), body[k]? = some bi → ∀ cc l, bi.li_i ≠ .Lcond cc l)
    (hfr : ∀ q ∈ ImageAddrFrame.bodyNamesI body,
      frame q = frameP (Params.ofBody body) (frameRsp body sa) q)
    (fn : String) (b t : LstateMF) (hfn : b.prog.lfn = fn) (hbpc : b.prog.base.reg.lpc = 0)
    (s : LstateA) (zf : Bool)
    (hrel : ImgRel frame slotArr base (cellBody slotArr body) b s zf)
    (hpc : s.reg.lpc = 0)
    (hent : ∀ R, DecodePrinted.gpOk R = true →
      s.reg.getW R 64 = some (sa.regs (DecodePrinted.phys R)))
    (hmem : s.mem = sa.mem) (fuel : Nat)
    (hrun : lsemFuelMemF (singletonProgM fn B) fuel b = some t)
    (hok : RunIdxOk (singletonProgM fn B) fuel b) (hofa : ∀ r ∈ outs, faB r = false) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ ∀ r a, r ∈ outs → frame r = some a → Disjoint8 (redW (frameRsp body sa)) a →
        t.prog.base.reg.lvm r = ⟨64, read64 sa'.mem a⟩ := by
  obtain ⟨prog, sa', hdec, hh, hobs⟩ := virt_bytesC_noCall hck hpr hphys hgate hsep hN hF hnc
    hfr fn b t hfn hbpc s zf hrel hpc hent hmem fuel hrun hok hofa
  exact ⟨prog, sa', hdec, halts_of_haltsNoCall hh, hobs⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells
