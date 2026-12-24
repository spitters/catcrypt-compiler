/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import Std.Data.String.ToNat
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter
public import CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemStepFrame

/-!
# Two-source carry adds with a stack slot

The two-source carry add `ADCX:64 d, [d, s]` reads and writes the carry flag, and the printed
class has it on registers only. `slotCarryBody` rewrites each such add with a stack slot
`k.N` among its operands to an add on registers between plain moves, which keep the flags:

* `d` a register, `s` a slot: `MOV R15, s; ADCX d, R15`;
* `d` a slot, `s` a register: `MOV R15, d; ADCX R15, s; MOV d, R15`;
* both slots: `MOV park, RBX; MOV RBX, s; MOV R15, d; ADCX R15, RBX; MOV d, R15; MOV RBX, park`
  with `park` a slot that the body does not name.

A carry-out `ADCXHI:64 k, ss` into a slot `k` becomes `ADCXHI:64 R15, ss; MOV:64 k, R15`
(`carryOut?`, `outOp`), since the class has its destination on registers only.

`R15` is the reload scratch of the printer: the allocation gives it to no name, and in an
allocated body it holds a value only between the save of `RDX` and its restore around a `MULX`
and between the instructions of one reload.

## Main results

* `slotCarryBody_eq_self`: the pass is the identity on a body without such an add.
* `forall_slotCarryBody`: a property of the instructions that the new instructions keep holds
  on the output.
* `kept_slotCarryBody`: the output has no carry add with a slot and no carry-out into a slot.
* `getLast?_slotCarryBody`, `filter_slotCarryBody`: the last instruction and the
  instructions that are no `Lopn` are those of the body.
* `mem_names_slotCarryBody`: the names of the output.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.SlotCarry

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter

/-! ## 1. The pass -/

/-- The name is a stack slot `k.N`. -/
def isSlot (x : String) : Bool := hasPrefix x "k."

/-- The operands `(d, s)` of a carry add `ADCX:64 d, [d, s]` with a stack slot. -/
def tiedCarry? : LinstrR → Option (String × String)
  | .Lopn [.reg d] o [.reg a, .reg s] =>
      if o = "ADCX:64" ∧ a = d ∧ (isSlot d || isSlot s) = true then some (d, s) else none
  | _ => none

/-- The slot after the largest slot index of the body. -/
def parkSlot (b : Lcmd) : String := "k." ++ toString ((maxSpillIdx b).getD 0 + 1)

/-- The move `MOV:64 d, s` with the tag `ii`. -/
def movOp (ii : Nat) (d s : String) : Linstr := ⟨ii, .Lopn [.reg d] "MOV:64" [.reg s]⟩

/-- The carry add `ADCX:64 d, [d, s]` with the tag `ii`. -/
def adcOp (ii : Nat) (d s : String) : Linstr := ⟨ii, .Lopn [.reg d] "ADCX:64" [.reg d, .reg s]⟩

/-- The instructions of the carry add `ADCX:64 d, [d, s]` with a stack slot. -/
def carrySeg (park : String) (ii : Nat) (d s : String) : Lcmd :=
  if isSlot d then
    if isSlot s then
      [movOp ii park "RBX", movOp ii "RBX" s, movOp ii "R15" d, adcOp ii "R15" "RBX",
        movOp ii d "R15", movOp ii "RBX" park]
    else [movOp ii "R15" d, adcOp ii "R15" s, movOp ii d "R15"]
  else [movOp ii "R15" s, adcOp ii d "R15"]

/-- The destination and the sources of a carry-out `ADCXHI:64 d, ss` into a stack slot. -/
def carryOut? : LinstrR → Option (String × List LOperand)
  | .Lopn [.reg d] o ss => if o = "ADCXHI:64" ∧ isSlot d = true then some (d, ss) else none
  | _ => none

/-- The carry-out `ADCXHI:64 R15, ss` with the tag `ii`. -/
def outOp (ii : Nat) (ss : List LOperand) : Linstr := ⟨ii, .Lopn [.reg "R15"] "ADCXHI:64" ss⟩

/-- The instruction is neither a two-source carry add with a slot nor a carry-out into a slot:
    the pass keeps it. -/
abbrev Kept (i : LinstrR) : Prop := tiedCarry? i = none ∧ carryOut? i = none

/-- The instructions of an instruction in the output. -/
def slotCarryInstr (park : String) (i : Linstr) : Lcmd :=
  match tiedCarry? i.li_i with
  | some (d, s) => carrySeg park i.li_ii d s
  | none =>
      match carryOut? i.li_i with
      | some (d, ss) => [outOp i.li_ii ss, movOp i.li_ii d "R15"]
      | none => [i]

/-- **The two-source carry adds and the carry-outs of a body on registers.** -/
def slotCarryBody (b : Lcmd) : Lcmd := b.flatMap (slotCarryInstr (parkSlot b))

/-- The recognised instructions. -/
theorem tiedCarry?_eq_some {i : LinstrR} {d s : String} :
    tiedCarry? i = some (d, s) ↔
      i = .Lopn [.reg d] "ADCX:64" [.reg d, .reg s] ∧ (isSlot d || isSlot s) = true := by
  unfold tiedCarry?
  split
  · grind
  · grind

/-- The recognised carry-outs. -/
theorem carryOut?_eq_some {i : LinstrR} {d : String} {ss : List LOperand} :
    carryOut? i = some (d, ss) ↔ i = .Lopn [.reg d] "ADCXHI:64" ss ∧ isSlot d = true := by
  unfold carryOut?
  split <;> grind

/-- An instruction that is neither a carry add with a slot nor a carry-out into a slot stays as
    it is. -/
theorem slotCarryInstr_of_none {park : String} {i : Linstr} (h : Kept i.li_i) :
    slotCarryInstr park i = [i] := by
  simp [slotCarryInstr, h.1, h.2]

/-- **The pass is the identity on a body without a two-source carry add with a slot and without
    a carry-out into a slot.** -/
theorem slotCarryBody_eq_self {b : Lcmd} (h : ∀ i ∈ b, Kept i.li_i) :
    slotCarryBody b = b := by
  unfold slotCarryBody
  have e : ∀ i ∈ b, slotCarryInstr (parkSlot b) i = [i] := fun i hi =>
    slotCarryInstr_of_none (h i hi)
  rw [List.flatMap_congr e]
  simp

/-! ## 2. The instructions of the output -/

/-- An instruction that the pass puts in place of the carry add or the carry-out `i`, at the
    slot `park`: a move between the operands of a carry add `i`, `R15`, `RBX` and `park` with at
    most one slot, a carry add on names that are no slots, the carry-out `i` into `R15`, or the
    move of `R15` into the slot of the carry-out `i`. -/
inductive SlotCarryOp (park : String) (i j : Linstr) : Prop
  /-- A move. -/
  | mov (d s x y : String) (hi : tiedCarry? i.li_i = some (d, s))
      (hx : x ∈ [d, "R15", "RBX", park]) (hy : y ∈ [d, s, "R15", "RBX", park])
      (hs : (isSlot x && isSlot y) = false) (hj : j = movOp i.li_ii x y)
  /-- A carry add. -/
  | adc (d s x y : String) (hi : tiedCarry? i.li_i = some (d, s))
      (hx : x ∈ [d, "R15"]) (hy : y ∈ [s, "R15", "RBX"])
      (hsx : isSlot x = false) (hsy : isSlot y = false) (hj : j = adcOp i.li_ii x y)
  /-- The carry-out into `R15`. -/
  | out (d : String) (ss : List LOperand) (hi : carryOut? i.li_i = some (d, ss))
      (hj : j = outOp i.li_ii ss)
  /-- The move of the carry-out into its slot. -/
  | outMov (d : String) (ss : List LOperand) (hi : carryOut? i.li_i = some (d, ss))
      (hj : j = movOp i.li_ii d "R15")

/-- `R15` is no slot. -/
@[simp, grind =] theorem isSlot_R15 : isSlot "R15" = false := by decide

/-- `RBX` is no slot. -/
@[simp, grind =] theorem isSlot_RBX : isSlot "RBX" = false := by decide

/-- The new slot is a slot. -/
@[simp, grind =] theorem isSlot_parkSlot (b : Lcmd) : isSlot (parkSlot b) = true := by
  simp [isSlot, parkSlot, hasPrefix, String.toList_append]

/-- An instruction of the segment of `i` is `i`, which the pass keeps, or a new
    instruction. -/
theorem mem_slotCarryInstr {park : String} (hp : isSlot park = true) {i j : Linstr}
    (h : j ∈ slotCarryInstr park i) :
    (j = i ∧ Kept i.li_i) ∨ SlotCarryOp park i j := by
  unfold slotCarryInstr at h
  split at h
  next d s hds =>
    have hm := SlotCarryOp.mov (park := park) (i := i) (j := j) d s
    have ha := SlotCarryOp.adc (park := park) (i := i) (j := j) d s
    have hd := (tiedCarry?_eq_some.mp hds).2
    unfold carrySeg at h
    grind
  next =>
    split at h
    next d ss hds =>
      have ho := SlotCarryOp.out (park := park) (i := i) (j := j) d ss
      have hm := SlotCarryOp.outMov (park := park) (i := i) (j := j) d ss
      grind
    next => grind

/-- An instruction of the output is an instruction of the body that the pass keeps, or a new
    instruction of an instruction of the body. -/
theorem mem_slotCarryBody {b : Lcmd} {j : Linstr} (h : j ∈ slotCarryBody b) :
    (j ∈ b ∧ Kept j.li_i) ∨ ∃ i ∈ b, SlotCarryOp (parkSlot b) i j := by
  obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp h
  have hm := mem_slotCarryInstr (isSlot_parkSlot b) hj
  grind

/-- **A property of the instructions of a body holds on the output** when the new
    instructions keep it. -/
theorem forall_slotCarryBody {b : Lcmd} {P : Linstr → Prop} (h : ∀ i ∈ b, P i)
    (hop : ∀ i ∈ b, ∀ j, SlotCarryOp (parkSlot b) i j → P i → P j) :
    ∀ j ∈ slotCarryBody b, P j := by
  intro j hj
  have hm := mem_slotCarryBody hj
  grind

/-- **The output has no two-source carry add with a slot and no carry-out into a slot.** -/
theorem kept_slotCarryBody (b : Lcmd) : ∀ j ∈ slotCarryBody b, Kept j.li_i := by
  intro j hj
  rcases mem_slotCarryBody hj with h | ⟨i, hi, h⟩
  · exact h.2
  · cases h with
    | mov d s x y hi hx hy hs hj => subst hj; simp [Kept, movOp, tiedCarry?, carryOut?]
    | adc d s x y hi hx hy hsx hsy hj =>
      subst hj; simp [Kept, adcOp, tiedCarry?, carryOut?, hsx, hsy]
    | out d ss hi hj =>
      subst hj
      refine ⟨?_, by simp [outOp, carryOut?]⟩
      unfold tiedCarry?
      split <;> grind [outOp]
    | outMov d ss hi hj => subst hj; simp [Kept, movOp, tiedCarry?, carryOut?]

/-- The pass is idempotent. -/
theorem slotCarryBody_slotCarryBody (b : Lcmd) :
    slotCarryBody (slotCarryBody b) = slotCarryBody b :=
  slotCarryBody_eq_self (kept_slotCarryBody b)

/-! ## 3. The last instruction, the labels, the jumps and the length -/

/-- A segment is not empty. -/
theorem slotCarryInstr_ne_nil (park : String) (i : Linstr) : slotCarryInstr park i ≠ [] := by
  unfold slotCarryInstr carrySeg
  grind

/-- **The last instruction of the output is that of the body**, when the pass keeps it, for
    instance the return. -/
theorem getLast?_slotCarryBody {b : Lcmd}
    (h : ∀ i, b.getLast? = some i → Kept i.li_i) :
    (slotCarryBody b).getLast? = b.getLast? := by
  unfold slotCarryBody
  generalize parkSlot b = park
  rcases List.eq_nil_or_concat b with rfl | ⟨l, i, rfl⟩
  · simp
  · have hi : Kept i.li_i := h i (by simp)
    simp [slotCarryInstr_of_none hi]

/-- A predicate that holds on no `Lopn` selects the same instructions of a segment and of its
    source. -/
theorem filter_slotCarryInstr {p : Linstr → Bool}
    (hp : ∀ ii ds o ss, p ⟨ii, .Lopn ds o ss⟩ = false) (park : String) (i : Linstr) :
    (slotCarryInstr park i).filter p = [i].filter p := by
  obtain ⟨ii, w⟩ := i
  unfold slotCarryInstr
  split
  next d s hds =>
    have he := (tiedCarry?_eq_some.mp hds).1
    simp only at he
    subst he
    simp only [carrySeg, movOp, adcOp]
    split_ifs <;> simp [hp]
  next =>
    split
    next d ss hds =>
      have he := (carryOut?_eq_some.mp hds).1
      simp only at he
      subst he
      simp [outOp, movOp, hp]
    next => simp

/-- **The labels, the jumps, the calls and the returns of the output are those of the body**,
    in the same order: a predicate that holds on no `Lopn` selects the same instructions. -/
theorem filter_slotCarryBody {p : Linstr → Bool}
    (hp : ∀ ii ds o ss, p ⟨ii, .Lopn ds o ss⟩ = false) (b : Lcmd) :
    (slotCarryBody b).filter p = b.filter p := by
  unfold slotCarryBody
  generalize parkSlot b = park
  induction b with
  | nil => simp
  | cons i b ih =>
    rw [List.flatMap_cons, List.filter_append, ih, filter_slotCarryInstr hp]
    simp [← List.filter_append]

/-- The pass does not shorten a body. -/
theorem length_slotCarryBody_le (b : Lcmd) : b.length ≤ (slotCarryBody b).length := by
  unfold slotCarryBody
  generalize parkSlot b = park
  induction b with
  | nil => simp
  | cons i b ih =>
    have h := List.length_pos_iff.mpr (slotCarryInstr_ne_nil park i)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-! ## 4. The names -/

/-- **Every name of the output** is a name of the body, `R15`, `RBX` or the new slot. -/
theorem mem_names_slotCarryBody {b : Lcmd} {j : Linstr} (hj : j ∈ slotCarryBody b)
    {n : String} (hn : n ∈ instrNames j.li_i) :
    (∃ i ∈ b, n ∈ instrNames i.li_i) ∨ n = "R15" ∨ n = "RBX" ∨ n = parkSlot b := by
  rcases mem_slotCarryBody hj with h | ⟨i, hi, h⟩
  · exact Or.inl ⟨j, h.1, hn⟩
  · have hmem : ∀ d s, tiedCarry? i.li_i = some (d, s) →
        d ∈ instrNames i.li_i ∧ s ∈ instrNames i.li_i := by
      intro d s hds
      rw [(tiedCarry?_eq_some.mp hds).1]
      simp [instrNames, opNames]
    cases h with
    | mov d s x y hds hx hy hs hj =>
      have := hmem d s hds
      have hn' : n = x ∨ n = y := by simpa [hj, movOp, instrNames, opNames] using hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      grind
    | adc d s x y hds hx hy hsx hsy hj =>
      have := hmem d s hds
      have hn' : n = x ∨ n = y := by simpa [hj, adcOp, instrNames, opNames] using hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      grind
    | out d ss hds hj =>
      have he := (carryOut?_eq_some.mp hds).1
      have hs : n = "R15" ∨ n ∈ instrNames i.li_i := by
        rw [he]
        simp only [hj, outOp, instrNames, List.flatMap_append, List.mem_append] at hn ⊢
        rcases hn with hn | hn
        · exact Or.inl (by simpa [opNames] using hn)
        · exact Or.inr (Or.inr hn)
      grind
    | outMov d ss hds hj =>
      have hd : d ∈ instrNames i.li_i := by
        rw [(carryOut?_eq_some.mp hds).1]
        simp [instrNames, opNames]
      have hn' : n = d ∨ n = "R15" := by simpa [hj, movOp, instrNames, opNames] using hn
      grind

/-- Every name of the body is a name of the output. -/
theorem names_subset_slotCarryBody {b : Lcmd} {i : Linstr} (hi : i ∈ b)
    {n : String} (hn : n ∈ instrNames i.li_i) :
    ∃ j ∈ slotCarryBody b, n ∈ instrNames j.li_i := by
  have hs : ∃ j ∈ slotCarryInstr (parkSlot b) i, n ∈ instrNames j.li_i := by
    cases hc : tiedCarry? i.li_i with
    | some p =>
      have he := (tiedCarry?_eq_some.mp hc).1
      have hn' : n = p.1 ∨ n = p.2 := by simp_all [instrNames, opNames]
      simp only [slotCarryInstr, hc, carrySeg]
      split_ifs <;> simp [instrNames, opNames, movOp, adcOp] <;> grind
    | none =>
      cases ho : carryOut? i.li_i with
      | none => exact ⟨i, by simp [slotCarryInstr, hc, ho], hn⟩
      | some p =>
        rw [(carryOut?_eq_some.mp ho).1] at hn
        simp only [slotCarryInstr, hc, ho]
        simp [instrNames, opNames, movOp, outOp] at hn ⊢
        grind
  obtain ⟨j, hj, hn'⟩ := hs
  exact ⟨j, List.mem_flatMap.mpr ⟨i, hi, hj⟩, hn'⟩

/-- **The names of memory cells, save slots and frame arrays**: a name that is not `R15`, not
    `RBX` and no slot `k.N` occurs in the output exactly when it occurs in the body. -/
theorem names_iff_slotCarryBody {b : Lcmd} {n : String} (h1 : n ≠ "R15") (h2 : n ≠ "RBX")
    (h3 : isSlot n = false) :
    (∃ j ∈ slotCarryBody b, n ∈ instrNames j.li_i) ↔ ∃ i ∈ b, n ∈ instrNames i.li_i := by
  constructor
  · rintro ⟨j, hj, hn⟩
    have := mem_names_slotCarryBody hj hn
    grind
  · rintro ⟨i, hi, hn⟩
    exact names_subset_slotCarryBody hi hn

/-! ## 5. The new slot -/

/-- A fold of a function that does not lower its accumulator does not lower it. -/
theorem le_foldl_getD {α : Type*} {f : Option Nat → α → Option Nat}
    (hf : ∀ c a, c.getD 0 ≤ (f c a).getD 0) (l : List α) (c : Option Nat) :
    c.getD 0 ≤ (l.foldl f c).getD 0 := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih => grind

/-- A fold of a function that does not lower its accumulator is at least the value it
    reaches at a member of the list. -/
theorem le_foldl_getD_of_mem {α : Type*} {f : Option Nat → α → Option Nat}
    (hf : ∀ c a, c.getD 0 ≤ (f c a).getD 0) {l : List α} {a : α} (ha : a ∈ l) {k : Nat}
    (hk : ∀ c, k ≤ (f c a).getD 0) (c : Option Nat) : k ≤ (l.foldl f c).getD 0 := by
  induction l generalizing c with
  | nil => simp at ha
  | cons b l ih =>
    have hm := le_foldl_getD hf l
    grind

/-- The index of the slot name `k.N` is `N`. -/
theorem strDropToNat?_slot (n : Nat) : strDropToNat? ("k." ++ toString n) 2 = some n := by
  have h : strDropToNat? ("k." ++ toString n) 2 = strToNat? (toString n) := by
    simp [strDropToNat?, strToNat?, String.toList_append]
  rw [h, strToNat?_eq]
  exact Nat.toNat?_repr n

/-- **The new slot is no operand of the body.** -/
theorem parkSlot_not_mem {b : Lcmd} {i : Linstr} (hi : i ∈ b) {ds ss : List LOperand}
    {o : String} (hl : i.li_i = .Lopn ds o ss) : LOperand.reg (parkSlot b) ∉ ds ++ ss := by
  intro hm
  have hk : (maxSpillIdx b).getD 0 + 1 ≤ (maxSpillIdx b).getD 0 := by
    have hx := strDropToNat?_slot ((maxSpillIdx b).getD 0 + 1)
    have hs := isSlot_parkSlot b
    conv_rhs => unfold maxSpillIdx
    refine le_foldl_getD_of_mem ?_ hi ?_ none
    · intro c a
      split
      · refine le_foldl_getD ?_ _ c
        grind
      · simp
    · intro c
      simp only [hl]
      refine le_foldl_getD_of_mem ?_ hm ?_ c
      · grind
      · grind [isSlot, parkSlot]
  omega

end CatCrypt.Crypto.SecureCompilation.X86Backend.SlotCarry
