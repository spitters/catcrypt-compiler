/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallW

/-!
# Address loads of frame arrays into narrow registers

The width analysis `oneBitTab` of a body keeps the mark of a register that a cast left narrow
across the address load `LEA:64 d, q` of a frame array `q`, since the symbolic step of this load
fails. A later access through `d` is then refused. `widenLeas` puts the move `MOV:64 d, #0`
before each such load into a register `d` that the analysis holds narrow. The move removes the
mark, keeps the flags, and its value is overwritten by the load.

## Main results

* `widenLeas_eq_self`, `widenLeas_eq_self_of_names`: the pass is the identity on a body without
  an address load of a frame array, in particular on a body without a frame-array name.
* `mem_widenLeas`, `forall_widenLeas`: an instruction of the output is an instruction of the
  body or a new move, and a property that the new moves have holds on the output.
* `sublist_widenLeas`, `length_widenLeas_le`: the body is a sublist of the output, which is
  longer by at most the number of address loads of frame arrays.
* `getLast?_widenLeas`, `filter_widenLeas`: the last instruction and the instructions that are
  no `Lopn` are those of the body.
* `names_iff_widenLeas`: the names of the output are those of the body.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.FrameLeaWiden

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter (faB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (frameNames frameMark)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallW (oneBitTab)

/-! ## 1. The pass -/

/-- The destination of an address load `LEA:64 d, q` of a frame-array name `q`. -/
def faLeaDst? : LinstrR → Option String
  | .Lopn [.reg d] o [.reg q] => if o == "LEA:64" && faB q then some d else none
  | _ => none

/-- The move `MOV:64 d, #0` with the tag `ii`. -/
def zeroOp (ii : Nat) (d : String) : Linstr := ⟨ii, .Lopn [.reg d] "MOV:64" [.imm 0]⟩

/-- An instruction in the output of `widenLeas`, at the names `W` that the width analysis holds
    narrow before it: an address load of a frame array into a name of `W` follows the move of
    `0` into this name; every other instruction is kept. -/
def widenLea (W : List String) (i : Linstr) : Lcmd :=
  match faLeaDst? i.li_i with
  | some d => if W.contains d then [zeroOp i.li_ii d, i] else [i]
  | none => [i]

/-- `widenLea` at each instruction of a body whose first position is `k`, at the table `tab` of
    the narrow names by position. -/
def widenAt (tab : Array (List String)) (body : Lcmd) (k : Nat) : Lcmd :=
  (body.zipIdx k).flatMap fun p => widenLea (tab.getD p.2 []) p.1

/-- **The address loads of frame arrays into registers of full width**: `widenLea` at each
    instruction, at the width analysis `oneBitTab` of the body. A body without an address load of
    a frame array is unchanged, and its analysis is not computed. -/
def widenLeas (body : Lcmd) : Lcmd :=
  if body.any fun i => (faLeaDst? i.li_i).isSome then
    widenAt (oneBitTab (frameMark (frameNames body)) body) body 0
  else body

/-- The recognised instructions. -/
theorem faLeaDst?_eq_some {i : LinstrR} {d : String} :
    faLeaDst? i = some d ↔ ∃ q, i = .Lopn [.reg d] "LEA:64" [.reg q] ∧ faB q = true := by
  unfold faLeaDst?
  split
  · grind
  · grind

/-- **The pass is the identity on a body without an address load of a frame array.** -/
theorem widenLeas_eq_self {b : Lcmd} (h : ∀ i ∈ b, faLeaDst? i.li_i = none) :
    widenLeas b = b := by
  grind [widenLeas]

/-- **The pass is the identity on a body without a frame-array name.** -/
theorem widenLeas_eq_self_of_names {b : Lcmd}
    (h : ∀ i ∈ b, ∀ n ∈ instrNames i.li_i, faB n = false) : widenLeas b = b := by
  refine widenLeas_eq_self fun i hi => ?_
  cases hd : faLeaDst? i.li_i with
  | none => rfl
  | some d =>
    obtain ⟨q, he, hq⟩ := faLeaDst?_eq_some.mp hd
    have hn := h i hi q
    simp_all [instrNames, opNames]

/-- The pass on the empty body. -/
@[simp] theorem widenLeas_nil : widenLeas [] = [] := by
  simp [widenLeas]

/-- The scan at a first instruction. -/
theorem widenAt_cons (tab : Array (List String)) (i : Linstr) (b : Lcmd) (k : Nat) :
    widenAt tab (i :: b) k = widenLea (tab.getD k []) i ++ widenAt tab b (k + 1) := by
  simp [widenAt]

/-- A property of all scans of a body and of the body holds on the output of the pass. -/
theorem widenLeas_cases {b : Lcmd} {P : Lcmd → Prop} (h0 : P b)
    (h : ∀ tab, P (widenAt tab b 0)) : P (widenLeas b) := by
  grind [widenLeas]

/-! ## 2. The instructions of the output -/

/-- An instruction of the scan is an instruction of the body or a new move. -/
theorem mem_widenAt {tab : Array (List String)} {b : Lcmd} {k : Nat} {j : Linstr}
    (h : j ∈ widenAt tab b k) :
    j ∈ b ∨ ∃ i ∈ b, ∃ d, faLeaDst? i.li_i = some d ∧ j = zeroOp i.li_ii d := by
  induction b generalizing k with
  | nil => simp [widenAt] at h
  | cons i b ih => grind [widenAt_cons, widenLea]

/-- **An instruction of the output** is an instruction of the body, or the move of `0` into the
    destination of an address load of a frame array of the body. -/
theorem mem_widenLeas {b : Lcmd} {j : Linstr} (h : j ∈ widenLeas b) :
    j ∈ b ∨ ∃ i ∈ b, ∃ d, faLeaDst? i.li_i = some d ∧ j = zeroOp i.li_ii d := by
  grind [widenLeas, mem_widenAt]

/-- **A property of the instructions of a body holds on the output** when the new moves have
    it. -/
theorem forall_widenLeas {b : Lcmd} {P : Linstr → Prop} (h : ∀ i ∈ b, P i)
    (hop : ∀ i ∈ b, ∀ d, faLeaDst? i.li_i = some d → P i → P (zeroOp i.li_ii d)) :
    ∀ j ∈ widenLeas b, P j := by
  intro j hj
  have hm := mem_widenLeas hj
  grind

/-- The body is a sublist of the scan. -/
theorem sublist_widenAt (tab : Array (List String)) (b : Lcmd) (k : Nat) :
    b.Sublist (widenAt tab b k) := by
  induction b generalizing k with
  | nil => simp
  | cons i b ih =>
    have hs : [i].Sublist (widenLea (tab.getD k []) i) := by grind [widenLea]
    have ha := hs.append (ih (k + 1))
    simpa [widenAt_cons] using ha

/-- **The body is a sublist of the output.** -/
theorem sublist_widenLeas (b : Lcmd) : b.Sublist (widenLeas b) := by
  exact widenLeas_cases (P := fun c => b.Sublist c) (.refl b) (sublist_widenAt · b 0)

/-- The length of the scan. -/
theorem length_widenAt_le (tab : Array (List String)) (b : Lcmd) (k : Nat) :
    (widenAt tab b k).length ≤ b.length + b.countP fun i => (faLeaDst? i.li_i).isSome := by
  induction b generalizing k with
  | nil => simp [widenAt]
  | cons i b ih => grind [widenAt_cons, widenLea]

/-- **The output has at most one new instruction for each address load of a frame array.** -/
theorem length_widenLeas_le (b : Lcmd) :
    (widenLeas b).length ≤ b.length + b.countP fun i => (faLeaDst? i.li_i).isSome := by
  grind [widenLeas, length_widenAt_le]

/-- The output is not shorter than the body. -/
theorem le_length_widenLeas (b : Lcmd) : b.length ≤ (widenLeas b).length := by
  exact (sublist_widenLeas b).length_le

/-! ## 3. The last instruction, the labels and the jumps -/

/-- The last instruction of the scan. -/
theorem getLast?_widenAt (tab : Array (List String)) (b : Lcmd) (k : Nat) :
    (widenAt tab b k).getLast? = b.getLast? := by
  induction b generalizing k with
  | nil => simp [widenAt]
  | cons i b ih =>
    have hs : (widenLea (tab.getD k []) i).getLast? = some i := by grind [widenLea]
    rw [widenAt_cons, List.getLast?_append, ih, hs]
    grind

/-- **The last instruction of the output is that of the body.** -/
@[simp] theorem getLast?_widenLeas (b : Lcmd) : (widenLeas b).getLast? = b.getLast? := by
  grind [widenLeas, getLast?_widenAt]

/-- A predicate that holds on no `Lopn` selects the same instructions of the scan and of the
    body. -/
theorem filter_widenAt {p : Linstr → Bool} (hp : ∀ ii ds o ss, p ⟨ii, .Lopn ds o ss⟩ = false)
    (tab : Array (List String)) (b : Lcmd) (k : Nat) :
    (widenAt tab b k).filter p = b.filter p := by
  induction b generalizing k with
  | nil => simp [widenAt]
  | cons i b ih => grind [widenAt_cons, widenLea, zeroOp]

/-- **The labels, the jumps, the calls and the returns of the output are those of the body**,
    in the same order: a predicate that holds on no `Lopn` selects the same instructions. -/
theorem filter_widenLeas {p : Linstr → Bool}
    (hp : ∀ ii ds o ss, p ⟨ii, .Lopn ds o ss⟩ = false) (b : Lcmd) :
    (widenLeas b).filter p = b.filter p := by
  grind [widenLeas, filter_widenAt]

/-! ## 4. The names -/

/-- Every name of the output is a name of the body. -/
theorem mem_names_widenLeas {b : Lcmd} {j : Linstr} (hj : j ∈ widenLeas b) {n : String}
    (hn : n ∈ instrNames j.li_i) : ∃ i ∈ b, n ∈ instrNames i.li_i := by
  rcases mem_widenLeas hj with h | ⟨i, hi, d, hd, rfl⟩
  · grind
  · obtain ⟨q, he, -⟩ := faLeaDst?_eq_some.mp hd
    refine ⟨i, hi, ?_⟩
    simp_all [instrNames, opNames, zeroOp]

/-- **The names of the output are those of the body.** -/
theorem names_iff_widenLeas {b : Lcmd} {n : String} :
    (∃ j ∈ widenLeas b, n ∈ instrNames j.li_i) ↔ ∃ i ∈ b, n ∈ instrNames i.li_i := by
  constructor
  · rintro ⟨j, hj, hn⟩
    exact mem_names_widenLeas hj hn
  · rintro ⟨i, hi, hn⟩
    exact ⟨i, (sublist_widenLeas b).subset hi, hn⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.FrameLeaWiden
