/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
public import CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer

/-!
# Tied destinations of the adds in the allocation input

An add of the machine overwrites its first source. When the destination of an add in the code
given to the allocation has another name than its first source, the allocation may give the two
names different locations, and the printed body then copies the source. `tieAdds` renames the
destination to the first source when that source is dead after the add, so that both have one
live range and one location. The first source of a two-address add is copied by the
`MOV:64` in front of it (`FlagChain.twoAddr`); the pass treats that copy as the add, and it
becomes a copy of a register to itself, which the later passes remove.

The pass has no semantic theorem: the validator of the allocated body checks the result.

## Main definitions

* `occNames`, `Span`, `spans`: the names of an instruction, and the first and last position of
  each name of a code with its block.
* `tieSite?`: the destination and the first source of an add, or of the copy in front of a
  two-address add.
* `tieTable`, `tieName`: the renaming, on the block-local body registers that the local
  renaming `RegionRemat.localNames` may rename.
* `tieAdds`: the pass.

## Main results

* `length_tieAdds`, `getElem?_tieAdds`: one instruction for each instruction of the code, the
  instruction at the same position under `tieName`.
* `tieName_cases`: a renamed name and its new name are names of `RegionRemat.localOkK`, and the
  new name is a name of the code.
* `tieName_of_not_ok`: every other name is kept.
* `mem_occNames_tieAdds`: the names of the output are names of the code.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.TieAdds

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM renLinstrR renOperand)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat

/-! ## The occurrences of the names -/

/-- The names of an instruction: the register names of the operands of an `Lopn`, and the names
    `fixedOf` of every other instruction. -/
def occNames (i : LinstrRM) : List String :=
  match i.1 with
  | .Lopn ds _ ss => (ds ++ ss).flatMap opRegNames
  | _ => fixedOf i

/-- The occurrences of a name: its first and last position, the block of the first one, and
    whether every occurrence is in that block. -/
structure Span where
  /-- The first position. -/
  first : Nat
  /-- The last position. -/
  last : Nat
  /-- The block of the first position. -/
  block : Nat
  /-- Every occurrence is in `block`. -/
  one : Bool

/-- The instruction ends a block: a shadow instruction of a call, or no `Lopn`. -/
def endsBlock (i : LinstrRM) : Bool :=
  match i.1 with
  | .Lopn _ o _ => "CALL:".isPrefixOf o
  | _ => true

/-- One instruction of `spans`: the table, the position and the block. -/
def spanStep (st : Std.HashMap String Span × Nat × Nat) (i : LinstrRM) :
    Std.HashMap String Span × Nat × Nat :=
  ((occNames i).foldl (fun m n =>
      match m[n]? with
      | none => m.insert n ⟨st.2.1, st.2.1, st.2.2, true⟩
      | some s => m.insert n { s with last := st.2.1, one := s.one && s.block == st.2.2 }) st.1,
    st.2.1 + 1, if endsBlock i then st.2.2 + 1 else st.2.2)

/-- The occurrences of each name of the code. -/
def spans (code : List LinstrRM) : Std.HashMap String Span :=
  (code.foldl spanStep ({}, 0, 0)).1

/-! ## The sites -/

/-- The mnemonic is an add or an add with a carry. -/
def isAddB (o : String) : Bool := ["ADD", "ADC", "ADCX", "ADOX"].contains (stripWidthTag o)

/-- The instruction is an add with destination and first source `d`. -/
def tiedAddB (d : String) (i : LinstrRM) : Bool :=
  match i.1 with
  | .Lopn [.reg e] o (.reg f :: _) => isAddB o && e == d && f == d
  | _ => false

/-- The destination and the first source of the instruction `i` with the next instruction
    `next`, when they differ and `i` is an add, or a `64`-bit copy into the first source of a
    two-address add. -/
def tieSite? (i : LinstrRM) (next : Option LinstrRM) : Option (String × String) :=
  match i.1 with
  | .Lopn [.reg d] o (.reg a :: ss) =>
      if d ≠ a ∧ (isAddB o || (o == "MOV:64" && ss.isEmpty && next.any (tiedAddB d))) = true then
        some (d, a) else none
  | _ => none

/-- The longest live range the pass builds, in instructions. A longer range is often spilled,
    which costs more than the copy. -/
def tieGap : Nat := 64

/-- The live range of `a` ends and that of `d` starts at position `k`, both in one block, and the
    range from the first position of `r` to the last of `d` has at most `tieGap` instructions. -/
def rangesB (sp : Std.HashMap String Span) (k : Nat) (d a r : String) : Bool :=
  match sp[d]?, sp[a]?, sp[r]? with
  | some sd, some sa, some sr =>
      sd.first == k && sa.last == k && sd.one && sa.one && sd.block == sa.block
        && decide (sd.last ≤ sr.first + tieGap)
  | _, _, _ => false

/-- The renaming `m` after the instruction `i` at position `k`: at a site whose names satisfy
    `ok` and `rangesB`, the destination gets the new name of the source. -/
def tieStep (ok : String → Bool) (sp : Std.HashMap String Span) (k : Nat)
    (m : Std.HashMap String String) (i : LinstrRM) (next : Option LinstrRM) :
    Std.HashMap String String :=
  match tieSite? i next with
  | some (d, a) =>
      if ok d && ok a && rangesB sp k d a (m.getD a a) then m.insert d (m.getD a a) else m
  | none => m

/-- `tieStep` along the code. -/
def tieGo (ok : String → Bool) (sp : Std.HashMap String Span) :
    Nat → Std.HashMap String String → List LinstrRM → Std.HashMap String String
  | _, m, [] => m
  | k, m, i :: rest => tieGo ok sp (k + 1) (tieStep ok sp k m i rest.head?) rest

/-! ## The pass -/

/-- The renaming of the pass, on the names `localOkK keep code`, whose name sets are computed
    once. The list `keep` holds the names read after the code. -/
def tieTable (keep : List String) (code : List LinstrRM) : Std.HashMap String String :=
  let fx := fixedNames code
  let ex := exposedNames code
  let cx := callExposedNames code
  tieGo (fun n => ((regIdx? n).isSome && !fx.contains n && !ex.contains n) &&
    !(keep.contains n || cx.contains n)) (spans code) 0 {} code

/-- The name of `x` in the output of the pass. -/
def tieName (keep : List String) (code : List LinstrRM) (x : String) : String :=
  (tieTable keep code).getD x x

/-- **The pass**: the destination of an add gets the name of its first source when that source
    is dead after the add, both are block-local body registers of one block outside `keep`, and
    the joint live range has at most `tieGap` instructions. -/
def tieAdds (keep : List String) (code : List LinstrRM) : List LinstrRM :=
  let m := tieTable keep code
  code.map (renRM fun x => m.getD x x)

/-! ## The renaming -/

/-- The first source of a site is a name of its instruction. -/
theorem mem_occNames_of_tieSite? {i : LinstrRM} {next : Option LinstrRM} {d a : String}
    (h : tieSite? i next = some (d, a)) : a ∈ occNames i := by
  unfold tieSite? at h
  split at h
  · grind [occNames, opRegNames]
  · grind

/-- The entries of a renaming: both names satisfy `ok` and the new name is in `N`. -/
def TableOk (ok : String → Bool) (N : List String) (m : Std.HashMap String String) : Prop :=
  ∀ x y, m[x]? = some y → ok x = true ∧ ok y = true ∧ y ∈ N

/-- `tieStep` preserves `TableOk` at the names of the code. -/
theorem TableOk.tieStep {ok : String → Bool} {N : List String} {m : Std.HashMap String String}
    (hm : TableOk ok N m) (sp : Std.HashMap String Span) (k : Nat) {i : LinstrRM}
    (next : Option LinstrRM) (hi : ∀ x ∈ occNames i, x ∈ N) :
    TableOk ok N (tieStep ok sp k m i next) := by
  unfold TieAdds.tieStep
  split
  · rename_i d a hs
    have ha : a ∈ N := hi a (mem_occNames_of_tieSite? hs)
    simp only [TableOk, Std.HashMap.getD_eq_getD_getElem?] at *
    grind
  · exact hm

/-- `tieGo` preserves `TableOk` at the names of the code. -/
theorem TableOk.tieGo {ok : String → Bool} {N : List String} (sp : Std.HashMap String Span)
    (code : List LinstrRM) (hN : ∀ i ∈ code, ∀ x ∈ occNames i, x ∈ N) (k : Nat)
    (m : Std.HashMap String String) (hm : TableOk ok N m) :
    TableOk ok N (tieGo ok sp k m code) := by
  induction code generalizing k m with
  | nil => grind [TieAdds.tieGo]
  | cons i rest ih => grind [TieAdds.tieGo, TableOk.tieStep]

/-- **The renamed names**: `tieName` keeps `x`, or `x` and its new name are names that
    `localNames keep` may rename and the new name is a name of the code. -/
theorem tieName_cases (keep : List String) (code : List LinstrRM) (x : String) :
    tieName keep code x = x ∨
      (localOkK keep code x = true ∧ localOkK keep code (tieName keep code x) = true ∧
        ∃ i ∈ code, tieName keep code x ∈ occNames i) := by
  have h : TableOk (localOkK keep code) (code.flatMap occNames) (tieTable keep code) := by
    refine TableOk.tieGo (spans code) code ?_ 0 {} ?_
    · grind
    · grind [TableOk]
  cases hx : (tieTable keep code)[x]? with
  | none => simp [tieName, Std.HashMap.getD_eq_getD_getElem?, hx]
  | some y =>
    obtain ⟨h1, h2, h3⟩ := h x y hx
    have e : tieName keep code x = y := by
      simp [tieName, Std.HashMap.getD_eq_getD_getElem?, hx]
    rw [e]
    exact Or.inr ⟨h1, h2, List.mem_flatMap.mp h3⟩

/-- **Every other name is kept**: a name that `localNames keep` does not rename, among them the
    names of `keep`, the array bases and the names that are no body register. -/
theorem tieName_of_not_ok {keep : List String} {code : List LinstrRM} {x : String}
    (h : localOkK keep code x = false) : tieName keep code x = x := by
  grind [tieName_cases]

/-! ## The output -/

/-- **One instruction for each instruction of the code.** -/
@[simp, grind =] theorem length_tieAdds (keep : List String) (code : List LinstrRM) :
    (tieAdds keep code).length = code.length := by
  simp [tieAdds]

/-- **The instruction at a position of the output** is the instruction of the code at that
    position with its names under `tieName`. -/
@[simp, grind =] theorem getElem?_tieAdds (keep : List String) (code : List LinstrRM) (k : Nat) :
    (tieAdds keep code)[k]? = code[k]?.map (renRM (tieName keep code)) := by
  rw [tieAdds, List.getElem?_map]
  rfl

/-- A name of a renamed operand is a name of the operand or the new name of one. -/
theorem mem_opRegNames_renOperand {σ : String → String} {o : LOperand} {x : String}
    (h : x ∈ opRegNames (renOperand σ o)) :
    x ∈ opRegNames o ∨ ∃ y ∈ opRegNames o, x = σ y := by
  cases o <;> grind [renOperand, opRegNames]

/-- A name of a renamed instruction is a name of the instruction or the new name of one. -/
theorem mem_occNames_renRM {σ : String → String} {i : LinstrRM} {x : String}
    (h : x ∈ occNames (renRM σ i)) : x ∈ occNames i ∨ ∃ y ∈ occNames i, x = σ y := by
  obtain ⟨j, t⟩ := i
  cases j with
  | Lopn ds o ss =>
    simp only [renRM, renLinstrR, occNames, ← List.map_append, List.mem_flatMap,
      List.mem_map] at h ⊢
    obtain ⟨_, ⟨p, hp, rfl⟩, hx⟩ := h
    rcases mem_opRegNames_renOperand hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨p, hp, hx⟩
    · exact Or.inr ⟨y, ⟨p, hp, hy⟩, rfl⟩
  | _ => exact Or.inl h

/-- **The names of the output are names of the code.** -/
theorem mem_occNames_tieAdds {keep : List String} {code : List LinstrRM} {j : LinstrRM}
    (hj : j ∈ tieAdds keep code) {x : String} (hx : x ∈ occNames j) :
    ∃ i ∈ code, x ∈ occNames i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  rcases mem_occNames_renRM hx with h | ⟨y, hy, rfl⟩
  · exact ⟨i, hi, h⟩
  · rcases tieName_cases keep code y with h | ⟨_, _, h⟩
    · refine ⟨i, hi, ?_⟩
      change tieName keep code y ∈ occNames i
      rw [h]
      exact hy
    · exact h

end CatCrypt.Crypto.SecureCompilation.X86Backend.TieAdds
