/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
public import Std.Data.HashMap

/-!
# Rematerialization of constant array indices and the allocation input passes

The linear scan spills a register that holds a constant array index when its live range is
long, and the spilled index is reloaded from its frame slot at each access. The constant-index
fold forgets frame slots, so such an access stays register-indexed and its array keeps a shape
guard that the reference lacks. `rematIdxCode` places a copy of the immediate move of the index
into a fresh name directly before each indexed access, so the index of the access has a live
range of two instructions and its value stays known.

The pass runs on the code given to the allocation (`List LinstrRM`). It has no semantic
theorem: the validator of the allocated body checks the result.

## Main definitions

* `idxReg?`, `withIdxReg` — the index register of a `LOADIDX`/`STOREIDX` access, and the
  access with another index register.
* `rematTable`, `rematDef?` — the body registers `r<k>` written exactly once, by an immediate
  move, with that move.
* `rematIdxWith`, `rematIdxCode` — the code with a fresh copy of the move before each access
  whose index has such a definition.
* `segPos` — the position map of a pass written as one segment per input instruction.
* `freshBase`, `bodyName` — fresh body register names `r<m>` above every name of the code.
* `carrySplit` — a carry-out binding `ADCXHI:64 x, …` read only far from it binds a fresh name,
  which a move then copies to `x`.
* `fixedNames`, `fixedOf`, `instrBases` — the names `localNames` keeps, among them every
  array base of the code.
* `localOk`, `localOkK` — the names `localNames` renames; `localOkK keep` leaves out the names
  of `keep`, the names read after the code.
* `localNamesOnce` — `localNames` with its name sets computed once, the compiled form.
* `localNames` — each definition of a block-local body register gets a fresh name, except a
  destination equal to the first source (`tiedDst?`), which keeps the name that source reads,
  and the names of `keep`; positions are kept.
* `OpFix`, `InstrFix`, `TiedRen`, `LocalRen` — the renaming of one instruction by
  `localNames`: kept names, tied destinations and array bases.
* `rematReach` — a copy of the immediate move reaching an indexed access that does not write
  its index, in its block, into a fresh name before the access, and a liveness instruction
  for the old index.
* `ReachSegW` — the segment of `rematReach` with an index the access does not write.
* `allocPrep`, `allocPrepPos`, `prepMap` — the three passes in the order `carrySplit`,
  `localNames`, `rematReach`, and the position in the code of each output instruction; each
  takes the list `keep` of the names read after the code.
* `segInv` — the first preimage of a position under a position map.

## Main results

* `rematIdxCode_nil` — the empty code is unchanged.
* `rematIdxWith_eq_self`, `rematIdxCode_eq_self`, `rematIdxWith_none` — code in which no
  indexed access has a constant index is unchanged.
* `rematIdxWith_length_le`, `rematIdxCode_length_le` — the code at most doubles in length.
* `lt_freshBase` — every body register name of the code has an index below `freshBase`.
* `carrySplit_eq_self`, `rematReach_eq_self`, `rematReach_eq_self_of_idxReg` — the passes are
  the identity where they find no site.
* `CarrySegB`, `forall₂_carrySplitGoB`: the segments of `carrySplitGo base` with the index
  of the fresh name at least `base`.
* `forall₂_carrySplitSegs`, `forall₂_localNames`, `forall₂_rematReachSegs` — the output of
  each pass, segment by segment, in terms of the instruction at its position.
* `mem_carrySplit`, `mem_rematReach`, `forall_carrySplit`, `forall_localNames`,
  `forall_rematReach`, `forall_allocPrep` — instruction-wise properties carry over to the
  output when they hold of the inserted and rewritten shapes.
* `getElem?_carrySplit`, `getElem?_localNames`, `getElem?_rematReach`,
  `length_allocPrepPos`, `lt_of_mem_allocPrepPos`, `pairwise_segPos`, `segPos_cons`,
  `mem_segPos`, `getElem?_allocPrepPos` — the position maps.
* `localOkK_nil` — with no name to keep, `localOkK` is `localOk`.
* `forall₂_localNames_fix` — every name of `fixedNames` and of `keep` is mapped to itself at
  every instruction of `localNames`, and tied destinations stay tied.
* `forall₂_localNames'`, `getElem?_localNames'`, `forall_localNames'` — `localNames` renames
  each instruction by `LocalRen`; `localRen_instrBases`, `localRen_arrIdx_head` and
  `localRen_tied` — a `LocalRen` keeps the array bases, a store destination equal to its
  base, and a destination equal to its first source.
* `reachImm?_eq_some_regWrites`, `forall₂_rematReachSegsW`, `mem_rematReach'`,
  `forall_rematReach'` — an access `rematReach` rewrites does not write its index.
* `forall_allocPrep'` — the preservation of `forall_allocPrep` with `LocalRen` and the
  liveness instruction related to its access.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem

/-- The index register `idx` of an indexed access: of a load
    `Lopn [.reg dst] "LOADIDX" [.arrIdx base idx s]` or of a store
    `Lopn [.reg dst] "STOREIDX" [.arrIdx base idx s, .reg val]`; `none` otherwise. -/
def idxReg? : LinstrR → Option String
  | .Lopn [.reg _] opn [.arrIdx _ idx _] => if opn = "LOADIDX" then some idx else none
  | .Lopn [.reg _] opn [.arrIdx _ idx _, .reg _] =>
      if opn = "STOREIDX" then some idx else none
  | _ => none

/-- The instruction with index register `y` in its leading `.arrIdx` source operand. -/
def withIdxReg (y : String) : LinstrR → LinstrR
  | .Lopn ds opn (.arrIdx b _ s :: rest) => .Lopn ds opn (.arrIdx b y s :: rest)
  | i => i

/-- A body register name `r<k>` (`regName k`). -/
def isBodyRegName (n : String) : Bool := n.startsWith "r" && (strDropToNat? n 1).isSome

/-- The destination `x` of an immediate move `Lopn [.reg x] opn [.imm c]` whose mnemonic is
    `MOV` up to its width tag (`stripWidthTag`); `none` otherwise. -/
def immMovDst? : LinstrR → Option String
  | .Lopn [.reg x] opn [.imm _] => if stripWidthTag opn = "MOV" then some x else none
  | _ => none

/-- The register names an instruction writes: the `.reg` destinations of an `Lopn`. -/
def regWrites : LinstrR → List String
  | .Lopn ds _ _ => ds.filterMap fun | .reg d => some d | _ => none
  | _ => []

/-- One step of `rematTable`: the write count of each register the instruction writes is
    incremented, and an immediate move is recorded as the definition of its destination. -/
def rematTableStep (m : Std.HashMap String (Nat × Option LinstrRM)) (i : LinstrRM) :
    Std.HashMap String (Nat × Option LinstrRM) :=
  let m := (regWrites i.1).foldl
    (fun m d => m.alter d fun
      | none => some (1, none)
      | some (n, e) => some (n + 1, e)) m
  match immMovDst? i.1 with
  | some x => m.modify x fun (n, _) => (n, some i)
  | none => m

/-- For each register written in `code`, the number of its writes and its last immediate
    move. -/
def rematTable (code : List LinstrRM) : Std.HashMap String (Nat × Option LinstrRM) :=
  code.foldl rematTableStep ∅

/-- The immediate move defining `x`, when `x` is a body register `r<k>` with exactly one write
    in the table's code and that write is an immediate move; `none` otherwise. -/
def rematDef? (tbl : Std.HashMap String (Nat × Option LinstrRM)) (x : String) :
    Option LinstrRM :=
  if isBodyRegName x then
    match tbl[x]? with
    | some (1, some i) => some i
    | _ => none
  else none

/-- The fresh register name of the copy placed before the instruction at position `n`. The
    prefix `#remat` is not produced by the export (body registers `r<k>`, arguments `a<j>`,
    pins `%livepin`, frame slots `k.N`/`kv.N`/`qsave.X`/`mem.*`, webs `D#c<j>`), and source
    identifiers do not begin with `#`, so the name occurs nowhere else in the code. -/
def rematName (n : Nat) : String := "#remat" ++ toString n

/-- The instruction with its single register destination replaced by `y`. -/
def renameDst (y : String) : LinstrRM → LinstrRM
  | (.Lopn [.reg _] opn srcs, t) => (.Lopn [.reg y] opn srcs, t)
  | i => i

/-- The image of the instruction `p.1` at position `p.2`: when it is an indexed access whose
    index has the definition `d`, the copy of `d` into `rematName p.2` followed by the access
    with index `rematName p.2`; otherwise the instruction itself. -/
def rematStep (def? : String → Option LinstrRM) (p : LinstrRM × Nat) : List LinstrRM :=
  match (idxReg? p.1.1).bind def? with
  | some d => [renameDst (rematName p.2) d, (withIdxReg (rematName p.2) p.1.1, p.1.2)]
  | none => [p.1]

/-- The code with a fresh copy of the definition `def? x` before each indexed access whose
    index register `x` has one, at the positions counted from `n`. -/
def rematIdxWith (def? : String → Option LinstrRM) (code : List LinstrRM) (n : Nat := 0) :
    List LinstrRM :=
  (code.zipIdx n).flatMap (rematStep def?)

/-- **Rematerialization of constant indices**: before each `LOADIDX`/`STOREIDX` whose index
    is a body register written exactly once in `code`, by an immediate move, a copy of that
    move into a fresh register, which the access then uses as its index. -/
def rematIdxCode (code : List LinstrRM) : List LinstrRM :=
  rematIdxWith (rematDef? (rematTable code)) code

/-- The empty code is unchanged, at any definitions and start position. -/
@[simp] theorem rematIdxWith_nil (def? : String → Option LinstrRM) (n : Nat) :
    rematIdxWith def? [] n = [] := by
  simp [rematIdxWith]

/-- The empty code is unchanged. -/
@[simp] theorem rematIdxCode_nil : rematIdxCode [] = [] := by
  simp [rematIdxCode]

/-- Code in which no indexed access has an index with a definition is unchanged. -/
theorem rematIdxWith_eq_self (def? : String → Option LinstrRM) (code : List LinstrRM)
    (n : Nat) (h : ∀ i ∈ code, ∀ x, idxReg? i.1 = some x → def? x = none) :
    rematIdxWith def? code n = code := by
  induction code generalizing n with
  | nil => simp
  | cons i is ih =>
    simp only [rematIdxWith] at ih ⊢
    have h0 : rematStep def? (i, n) = [i] := by
      simp only [rematStep]
      cases hx : idxReg? i.1 <;> simp_all
    rw [List.zipIdx_cons, List.flatMap_cons, h0, ih (n + 1) (fun j hj => h j (by simp [hj]))]
    rfl

/-- Without definitions the code is unchanged. -/
theorem rematIdxWith_none (code : List LinstrRM) (n : Nat) :
    rematIdxWith (fun _ => none) code n = code :=
  rematIdxWith_eq_self _ code n (by grind)

/-- **The code is unchanged when no indexed access has a constant index.** -/
theorem rematIdxCode_eq_self (code : List LinstrRM)
    (h : ∀ i ∈ code, ∀ x, idxReg? i.1 = some x → rematDef? (rematTable code) x = none) :
    rematIdxCode code = code :=
  rematIdxWith_eq_self _ code 0 h

/-- The code at most doubles in length. -/
theorem rematIdxWith_length_le (def? : String → Option LinstrRM) (code : List LinstrRM)
    (n : Nat) : (rematIdxWith def? code n).length ≤ 2 * code.length := by
  induction code generalizing n with
  | nil => simp
  | cons i is ih =>
    simp only [rematIdxWith] at ih ⊢
    have h0 : (rematStep def? (i, n)).length ≤ 2 := by
      simp only [rematStep]
      split <;> simp
    have := ih (n + 1)
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- **The rematerialized code is at most twice as long as the input.** -/
theorem rematIdxCode_length_le (code : List LinstrRM) :
    (rematIdxCode code).length ≤ 2 * code.length :=
  rematIdxWith_length_le _ code 0

/-! ## Segments and position maps -/

section Segments

variable {α : Type}

/-- The elements of the segments `segs`, each paired with the position of its segment,
    counted from `j`. -/
def segTagFrom : Nat → List (List α) → List (α × Nat)
  | _, [] => []
  | j, s :: ss => s.map (·, j) ++ segTagFrom (j + 1) ss

/-- **The position map of a segmented pass**: for each element of `segs.flatten`, the
    position of the segment it belongs to. -/
def segPos (segs : List (List α)) : List Nat := (segTagFrom 0 segs).map Prod.snd

/-- The first components of `segTagFrom` are the flattened segments. -/
@[simp] theorem map_fst_segTagFrom (j : Nat) (segs : List (List α)) :
    (segTagFrom j segs).map Prod.fst = segs.flatten := by
  induction segs generalizing j with
  | nil => simp [segTagFrom]
  | cons s ss ih => simp [segTagFrom, ih, Function.comp_def]

/-- An element of `segTagFrom j segs` belongs to the segment at its tag. -/
theorem mem_segTagFrom {j k : Nat} {segs : List (List α)} {a : α}
    (h : (a, k) ∈ segTagFrom j segs) : j ≤ k ∧ ∃ s, segs[k - j]? = some s ∧ a ∈ s := by
  induction segs generalizing j with
  | nil => simp [segTagFrom] at h
  | cons s ss ih =>
    simp only [segTagFrom, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨b, hb, rfl, rfl⟩ | h
    · exact ⟨le_refl _, s, by simp, hb⟩
    · obtain ⟨h1, t, ht, ha⟩ := ih h
      refine ⟨by omega, t, ?_, ha⟩
      have : k - j = (k - (j + 1)) + 1 := by omega
      rw [this]
      simpa using ht

/-- The tags of `segTagFrom` are non-decreasing. -/
theorem pairwise_segTagFrom (j : Nat) (segs : List (List α)) :
    ((segTagFrom j segs).map Prod.snd).Pairwise (· ≤ ·) := by
  induction segs generalizing j with
  | nil => simp [segTagFrom]
  | cons s ss ih =>
    simp only [segTagFrom, List.map_append, List.pairwise_append]
    refine ⟨?_, ih (j + 1), ?_⟩
    · simp only [List.map_map, Function.comp_def]
      simp
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      obtain ⟨⟨x, k⟩, hx, rfl⟩ := hb
      obtain ⟨⟨y, k'⟩, hy, rfl⟩ := ha
      simp only [Prod.mk.injEq] at hy
      obtain ⟨_, _, _, rfl⟩ := hy
      have := (mem_segTagFrom hx).1
      dsimp only
      omega

/-- The position map has one entry per output element. -/
@[simp] theorem length_segPos (segs : List (List α)) :
    (segPos segs).length = segs.flatten.length := by
  rw [segPos, List.length_map, ← map_fst_segTagFrom 0 segs, List.length_map]

/-- The position map is non-decreasing. -/
theorem pairwise_segPos (segs : List (List α)) : (segPos segs).Pairwise (· ≤ ·) :=
  pairwise_segTagFrom 0 segs

/-- Each entry of the position map is the position of a segment. -/
theorem lt_of_mem_segPos {segs : List (List α)} {k : Nat} (h : k ∈ segPos segs) :
    k < segs.length := by
  obtain ⟨⟨a, k'⟩, hm, rfl⟩ := List.mem_map.mp h
  obtain ⟨-, s, hs, -⟩ := mem_segTagFrom hm
  have := (List.getElem?_eq_some_iff.mp hs).1
  simpa using this

/-- **The output element at position `k` lies in the segment that the position map gives
    for `k`.** -/
theorem getElem?_segPos {segs : List (List α)} {k j : Nat} {a : α}
    (ha : segs.flatten[k]? = some a) (hj : (segPos segs)[k]? = some j) :
    ∃ s, segs[j]? = some s ∧ a ∈ s := by
  rw [← map_fst_segTagFrom 0 segs, List.getElem?_map] at ha
  rw [segPos, List.getElem?_map] at hj
  cases hp : (segTagFrom 0 segs)[k]? with
  | none => simp [hp] at ha
  | some p =>
    simp only [hp, Option.map_some, Option.some.injEq] at ha hj
    subst ha hj
    have hm : (p.1, p.2) ∈ segTagFrom 0 segs := List.mem_of_getElem? hp
    obtain ⟨-, s, hs, hs'⟩ := mem_segTagFrom hm
    exact ⟨s, by simpa using hs, hs'⟩

/-- The tags of `segTagFrom` from `j + 1` are those from `j` moved by one. -/
theorem map_snd_segTagFrom_succ (j : Nat) (ss : List (List α)) :
    (segTagFrom (j + 1) ss).map Prod.snd = ((segTagFrom j ss).map Prod.snd).map (· + 1) := by
  induction ss generalizing j with
  | nil => simp [segTagFrom]
  | cons s ss ih => simp [segTagFrom, ih, Function.comp_def]

/-- The position map of segments with a first segment. -/
theorem segPos_cons (s : List α) (ss : List (List α)) :
    segPos (s :: ss) = s.map (fun _ => 0) ++ (segPos ss).map (· + 1) := by
  simp only [segPos, segTagFrom, List.map_append, List.map_map]
  rw [map_snd_segTagFrom_succ 0]
  simp [Function.comp_def]

/-- The position map is `0` on the first segment. -/
theorem segPos_cons_getD_lt {s : List α} {ss : List (List α)} {n x : Nat}
    (h : x < s.length) : (segPos (s :: ss)).getD x n = 0 := by
  rw [segPos_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using h)]
  simp [h]

/-- The position map after the first segment is the position map of the rest moved by
    one. -/
theorem segPos_cons_getD_add (s : List α) (ss : List (List α)) (n x : Nat) :
    (segPos (s :: ss)).getD (s.length + x) (n + 1) = (segPos ss).getD x n + 1 := by
  rw [segPos_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [List.getD_eq_getElem?_getD]

/-- Each position of a code with non-empty segments is a value of the position map. -/
theorem mem_segPos {segs : List (List α)} (hne : ∀ s ∈ segs, s ≠ []) {j : Nat}
    (hj : j < segs.length) : j ∈ segPos segs := by
  induction segs generalizing j with
  | nil => simp at hj
  | cons s ss ih =>
    rw [segPos_cons]
    rcases j with _ | j
    · obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (hne s List.mem_cons_self)
      simp
    · have := ih (fun s' hs' => hne s' (List.mem_cons_of_mem _ hs')) (by simpa using hj)
      simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨j, this, rfl⟩

end Segments

/-- The first position `x ≤ n` whose image under `e` is at least `k`, and `n` when there is
    none. -/
def segInv (e : Nat → Nat) (n k : Nat) : Nat :=
  Nat.find (⟨n, Or.inl le_rfl⟩ : ∃ x, n ≤ x ∨ k ≤ e x)

/-- The first preimage is a position of the rewritten code or its end. -/
theorem segInv_le (e : Nat → Nat) (n k : Nat) : segInv e n k ≤ n :=
  Nat.find_min' _ (Or.inl le_rfl)

/-! ## Fresh body register names -/

/-- The register names an operand mentions: a plain register, the base of an array element,
    and the base and the index of a SIB element. -/
def opRegNames : LOperand → List String
  | .reg r => [r]
  | .arr b _ => [b]
  | .arrIdx b x _ => [b, x]
  | .imm _ => []

/-- The index `k` of a body register name `r<k>`. -/
def regIdx? (n : String) : Option Nat := if n.startsWith "r" then strDropToNat? n 1 else none

/-- The body register name `r<m>`. -/
def bodyName (m : Nat) : String := "r" ++ toString m

/-- One step of `freshBase`: the bound `m` raised above the index of each body register name
    among the operands of the instruction. -/
def freshStep (m : Nat) (i : LinstrRM) : Nat :=
  match i.1 with
  | .Lopn ds _ ss =>
      ((ds ++ ss).flatMap opRegNames).foldl
        (fun m n => max m (((regIdx? n).map (· + 1)).getD 0)) m
  | _ => m

/-- One more than the largest index of a body register name `r<k>` among the operands of
    the code; `0` when there is none. -/
def freshBase (code : List LinstrRM) : Nat := code.foldl freshStep 0

/-- The index bound of `freshStep` does not decrease along a name list. -/
theorem le_foldl_max (l : List String) (m : Nat) :
    m ≤ l.foldl (fun m n => max m (((regIdx? n).map (· + 1)).getD 0)) m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih => exact le_trans (Nat.le_max_left _ _) (ih _)

/-- The index bound of `freshStep` along a name list exceeds the index of each of its body
    register names. -/
theorem lt_foldl_max {l : List String} {n : String} {k : Nat} (hn : n ∈ l)
    (hk : regIdx? n = some k) (m : Nat) :
    k < l.foldl (fun m n => max m (((regIdx? n).map (· + 1)).getD 0)) m := by
  induction l generalizing m with
  | nil => simp at hn
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hn with rfl | hn
    · refine lt_of_lt_of_le ?_ (le_foldl_max _ _)
      simp [hk]
    · exact ih hn _

/-- The bound of `freshBase` does not decrease along the code. -/
theorem le_foldl_freshStep (code : List LinstrRM) (m : Nat) : m ≤ code.foldl freshStep m := by
  induction code generalizing m with
  | nil => simp
  | cons i is ih =>
    refine le_trans ?_ (ih _)
    unfold freshStep
    split
    · exact le_foldl_max _ _
    · exact le_refl _

/-- **Every body register name of the code has an index below `freshBase`**, so the names
    `bodyName (freshBase code + n)` occur nowhere in the code. -/
theorem lt_freshBase {code : List LinstrRM} {i : LinstrRM} (hi : i ∈ code)
    {ds ss : List LOperand} {o : String} (he : i.1 = .Lopn ds o ss) {n : String}
    (hn : n ∈ (ds ++ ss).flatMap opRegNames) {k : Nat} (hk : regIdx? n = some k) :
    k < freshBase code := by
  unfold freshBase
  generalize 0 = m
  induction code generalizing m with
  | nil => simp at hi
  | cons j js ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · refine lt_of_lt_of_le ?_ (le_foldl_freshStep _ _)
      unfold freshStep
      rw [he]
      exact lt_foldl_max hn hk _
    · exact ih hi _

/-! ## `carrySplit`: a carry-out binding through a short-lived name -/

/-- The move `MOV:64 x, t`. -/
def carryMov (x t : String) : LinstrRM :=
  (.Lopn [.reg x] (withWidthTag 64 "MOV") [.reg t], .reg none)

/-- Whether none of the first `g` instructions of `rest`, up to the first that is no `Lopn`,
    names `x`. -/
def farUse : Nat → List LinstrRM → String → Bool
  | 0, _, _ => true
  | _, [], _ => true
  | g + 1, i :: rest, x =>
      match i.1 with
      | .Lopn ds _ ss =>
          if ((ds ++ ss).flatMap opRegNames).contains x then false else farUse g rest x
      | _ => true

/-- The destination `x` of a carry-out binding `ADCXHI:64 x, …` that none of the first `g`
    instructions of `rest` names; `none` otherwise. -/
def carrySite? (g : Nat) (i : LinstrRM) (rest : List LinstrRM) : Option String :=
  match i.1 with
  | .Lopn [.reg x] o _ => if o == "ADCXHI:64" && farUse g rest x then some x else none
  | _ => none

/-- The segments of `carrySplit` from the `n`-th fresh name on. -/
def carrySplitGo (base g : Nat) : Nat → List LinstrRM → List (List LinstrRM)
  | _, [] => []
  | n, i :: rest =>
      match carrySite? g i rest with
      | some x =>
          [renameDst (bodyName (base + n)) i, carryMov x (bodyName (base + n))] ::
            carrySplitGo base g (n + 1) rest
      | none => [i] :: carrySplitGo base g n rest

/-- The segments of `carrySplit`, one per instruction of the code. -/
def carrySplitSegs (code : List LinstrRM) (g : Nat := 0) : List (List LinstrRM) :=
  carrySplitGo (freshBase code) g 0 code

/-- **The carry-out binding through a short-lived name.** A carry-out binding
    `ADCXHI:64 x, a, s, c` whose destination none of the next `g` instructions names
    (`farUse`) becomes `ADCXHI:64 r<m>, a, s, c ; MOV:64 x, r<m>` at a fresh body register
    `r<m>` (`m = freshBase code + n`, `n` the number of sites before it). The default gap
    `g = 0` splits every carry-out binding: a destination read within the gap
    `splitGap = 16` of the interval split may still be given a frame slot, which the
    printed-body check `instrOKWB` refuses as the destination of a carry-out. -/
def carrySplit (code : List LinstrRM) (g : Nat := 0) : List LinstrRM :=
  (carrySplitSegs code g).flatten

/-- The position map of `carrySplit`: the position in the code of each output
    instruction. -/
def carrySplitPos (code : List LinstrRM) (g : Nat := 0) : List Nat :=
  segPos (carrySplitSegs code g)

/-- The segment of `carrySplit` at the instruction `i`: `i` itself, or the binding with the
    fresh destination `r<m>` and the move from it. -/
def CarrySeg (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [i] ∨ ∃ x ss m, i.1 = .Lopn [.reg x] "ADCXHI:64" ss ∧
    s = [(.Lopn [.reg (bodyName m)] "ADCXHI:64" ss, i.2), carryMov x (bodyName m)]

/-- A site of `carrySite?` is a carry-out binding `ADCXHI:64 x, …`. -/
theorem carrySite?_eq_some {g : Nat} {i : LinstrRM} {rest : List LinstrRM} {x : String}
    (h : carrySite? g i rest = some x) : ∃ ss, i.1 = .Lopn [.reg x] "ADCXHI:64" ss := by
  obtain ⟨i1, t⟩ := i
  unfold carrySite? at h
  split at h
  · rename_i y o ss he
    simp only at he
    subst he
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨ss, by rw [hc.1]⟩
  · cases h

/-- Each segment of `carrySplitGo` is a `CarrySeg` of its instruction. -/
theorem forall₂_carrySplitGo (base g n : Nat) (l : List LinstrRM) :
    List.Forall₂ CarrySeg l (carrySplitGo base g n l) := by
  induction l generalizing n with
  | nil => exact List.Forall₂.nil
  | cons i rest ih =>
    unfold carrySplitGo
    split
    · rename_i x hx
      refine List.Forall₂.cons ?_ (ih _)
      obtain ⟨ss, he⟩ := carrySite?_eq_some hx
      refine Or.inr ⟨x, ss, base + n, he, ?_⟩
      obtain ⟨i1, t⟩ := i
      simp only at he
      subst he
      rfl
    · exact List.Forall₂.cons (Or.inl rfl) (ih _)

/-- The segment of `carrySplit` at an instruction, with the index of the fresh name at least
    `base`. -/
def CarrySegB (base : Nat) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [i] ∨ ∃ x ss m, base ≤ m ∧ i.1 = .Lopn [.reg x] "ADCXHI:64" ss ∧
    s = [(.Lopn [.reg (bodyName m)] "ADCXHI:64" ss, i.2), carryMov x (bodyName m)]

/-- Each segment of `carrySplitGo base g n` is a `CarrySegB base` of its instruction. -/
theorem forall₂_carrySplitGoB (base g n : Nat) (l : List LinstrRM) :
    List.Forall₂ (CarrySegB base) l (carrySplitGo base g n l) := by
  induction l generalizing n with
  | nil => exact List.Forall₂.nil
  | cons i rest ih =>
    unfold carrySplitGo
    split
    · rename_i x hx
      refine List.Forall₂.cons ?_ (ih _)
      obtain ⟨ss, he⟩ := carrySite?_eq_some hx
      refine Or.inr ⟨x, ss, base + n, Nat.le_add_right _ _, he, ?_⟩
      obtain ⟨i1, t⟩ := i
      simp only at he
      subst he
      rfl
    · exact List.Forall₂.cons (Or.inl rfl) (ih _)

/-- **Each segment of `carrySplit` is a `CarrySeg` of the instruction at its position.** -/
theorem forall₂_carrySplitSegs (code : List LinstrRM) (g : Nat) :
    List.Forall₂ CarrySeg code (carrySplitSegs code g) :=
  forall₂_carrySplitGo _ _ _ _

/-- The empty code is unchanged (unfolding of `carrySplit` at `[]`). -/
@[simp] theorem carrySplit_nil (g : Nat) : carrySplit [] g = [] := rfl

/-- Without carry-out bindings every segment of `carrySplitGo` is its instruction. -/
theorem carrySplitGo_eq_self (base g n : Nat) (l : List LinstrRM)
    (h : ∀ i ∈ l, ∀ x ss, i.1 ≠ .Lopn [.reg x] "ADCXHI:64" ss) :
    carrySplitGo base g n l = l.map ([·]) := by
  induction l generalizing n with
  | nil => rfl
  | cons i rest ih =>
    unfold carrySplitGo
    split
    · rename_i x hx
      obtain ⟨ss, he⟩ := carrySite?_eq_some hx
      exact absurd he (h i (by simp) x ss)
    · rw [ih _ (fun j hj => h j (by simp [hj]))]
      rfl

/-- **Code with no carry-out binding `ADCXHI:64 x, …` is unchanged.** -/
theorem carrySplit_eq_self (code : List LinstrRM) (g : Nat)
    (h : ∀ i ∈ code, ∀ x ss, i.1 ≠ .Lopn [.reg x] "ADCXHI:64" ss) :
    carrySplit code g = code := by
  rw [carrySplit, carrySplitSegs, carrySplitGo_eq_self _ _ _ _ h, ← List.flatMap_def]
  exact List.flatMap_singleton' code

/-- An element of the right list of `List.Forall₂ R` is related to an element of the left
    list. -/
theorem exists_mem_of_forall₂ {β γ : Type} {R : β → γ → Prop} {l : List β} {l' : List γ}
    (h : List.Forall₂ R l l') {b : γ} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, by simp [ha], h⟩

/-- The element at `j` of the right list of `List.Forall₂ R` is related to the element at `j`
    of the left list. -/
theorem getElem?_of_forall₂ {β γ : Type} {R : β → γ → Prop} {l : List β} {l' : List γ}
    (h : List.Forall₂ R l l') {j : Nat} {b : γ} (hb : l'[j]? = some b) :
    ∃ a, l[j]? = some a ∧ R a b := by
  induction h generalizing j with
  | nil => simp at hb
  | cons hr _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb ⊢
      subst hb
      exact ⟨_, rfl, hr⟩
    | succ j => simpa using ih (by simpa using hb)

/-- **An instruction of `carrySplit` is an instruction of the code, a carry-out binding of
    the code with a fresh destination, or a move from a fresh name.** -/
theorem mem_carrySplit {code : List LinstrRM} {g : Nat} {i : LinstrRM}
    (h : i ∈ carrySplit code g) :
    i ∈ code ∨
      (∃ x ss t m, (.Lopn [.reg x] "ADCXHI:64" ss, t) ∈ code ∧
        i = (.Lopn [.reg (bodyName m)] "ADCXHI:64" ss, t)) ∨
      ∃ x m, i = carryMov x (bodyName m) := by
  obtain ⟨s, hs, his⟩ := List.mem_flatten.mp h
  obtain ⟨j, hj, hr⟩ := exists_mem_of_forall₂ (forall₂_carrySplitSegs code g) hs
  rcases hr with rfl | ⟨x, ss, m, he, rfl⟩
  · exact Or.inl (by rw [List.mem_singleton.mp his]; exact hj)
  · obtain ⟨j1, t⟩ := j
    simp only at he
    subst he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at his
    rcases his with rfl | rfl
    · exact Or.inr (Or.inl ⟨x, ss, t, m, hj, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, m, rfl⟩)

/-- **`carrySplit` preserves an instruction-wise property** that holds of the carry-out
    binding with a fresh destination and of the move from it. -/
theorem forall_carrySplit {P : LinstrRM → Prop} {code : List LinstrRM} (g : Nat)
    (h : ∀ i ∈ code, P i)
    (hc : ∀ x ss t m, P (.Lopn [.reg x] "ADCXHI:64" ss, t) →
      P (.Lopn [.reg (bodyName m)] "ADCXHI:64" ss, t) ∧ P (carryMov x (bodyName m))) :
    ∀ i ∈ carrySplit code g, P i := by
  intro i hi
  obtain ⟨s, hs, his⟩ := List.mem_flatten.mp hi
  obtain ⟨j, hj, hr⟩ := exists_mem_of_forall₂ (forall₂_carrySplitSegs code g) hs
  rcases hr with rfl | ⟨x, ss, m, he, rfl⟩
  · rw [List.mem_singleton.mp his]
    exact h j hj
  · obtain ⟨j1, t⟩ := j
    simp only at he
    subst he
    have hP := hc x ss t m (h _ hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at his
    rcases his with rfl | rfl
    · exact hP.1
    · exact hP.2

/-- Segments of length at most `c` flatten to at most `c` times their number. -/
theorem sum_length_le {β : Type} (segs : List (List β)) (c : Nat)
    (h : ∀ s ∈ segs, s.length ≤ c) : (segs.map List.length).sum ≤ c * segs.length := by
  induction segs with
  | nil => simp
  | cons s ss ih =>
    have h1 := h s (by simp)
    have h2 := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- The code has as many segments as instructions. -/
@[simp] theorem length_carrySplitSegs (code : List LinstrRM) (g : Nat) :
    (carrySplitSegs code g).length = code.length :=
  (forall₂_carrySplitSegs code g).length_eq.symm

/-- The position map of `carrySplit` has one entry per output instruction. -/
@[simp] theorem length_carrySplitPos (code : List LinstrRM) (g : Nat) :
    (carrySplitPos code g).length = (carrySplit code g).length :=
  length_segPos _

/-- The positions of `carrySplitPos` are positions of the code. -/
theorem lt_of_mem_carrySplitPos {code : List LinstrRM} {g k : Nat}
    (h : k ∈ carrySplitPos code g) : k < code.length := by
  simpa using lt_of_mem_segPos h

/-- **The output instruction at `k` of `carrySplit` is in the segment of the instruction of
    the code at the position `carrySplitPos` gives.** -/
theorem getElem?_carrySplit {code : List LinstrRM} {g k j : Nat} {i : LinstrRM}
    (hi : (carrySplit code g)[k]? = some i) (hj : (carrySplitPos code g)[k]? = some j) :
    ∃ i0 s, code[j]? = some i0 ∧ CarrySeg i0 s ∧ i ∈ s := by
  obtain ⟨s, hs, his⟩ := getElem?_segPos hi hj
  obtain ⟨i0, h0, hr⟩ := getElem?_of_forall₂ (forall₂_carrySplitSegs code g) hs
  exact ⟨i0, s, h0, hr, his⟩

/-- The code at most doubles in length. -/
theorem length_carrySplit_le (code : List LinstrRM) (g : Nat) :
    (carrySplit code g).length ≤ 2 * code.length := by
  rw [carrySplit, List.length_flatten, ← length_carrySplitSegs code g]
  refine sum_length_le _ 2 fun s hs => ?_
  obtain ⟨j, -, hr⟩ := exists_mem_of_forall₂ (forall₂_carrySplitSegs code g) hs
  rcases hr with rfl | ⟨_, _, _, _, rfl⟩ <;> simp

/-! ## `localNames`: one name for each definition of a block-local register -/

/-- The names an operand reads as an operand of a destination list: none for a plain
    register, the base of an array element, the base and the index of a SIB element. -/
def dstReads : LOperand → List String
  | .arr b _ => [b]
  | .arrIdx b x _ => [b, x]
  | _ => []

/-- The array base an operand names: the base of an array element or of a SIB element. -/
def opBases : LOperand → List String
  | .arr b _ | .arrIdx b _ _ => [b]
  | _ => []

/-- The array bases of the operands of an instruction (loads and stores alike). -/
def instrBases : LinstrR → List String
  | .Lopn ds _ ss => (ds ++ ss).flatMap opBases
  | _ => []

/-- The array names of the constant-index array writes: the destination of a `ZEROARR` and the
    base register of a `STOREIMM`. -/
def constArrNames : LinstrR → List String
  | .Lopn [.reg b] "ZEROARR" _ => [b]
  | .Lopn _ "STOREIMM" (.reg b :: _) => [b]
  | _ => []

/-- The names of one instruction that `localNames` never renames: the array bases of its
    operands, the array names of its constant-index array writes, the register destinations of
    an `Lopn` whose tag is no register step and no load (array names), and the names of an
    instruction that is no `Lopn`. -/
def fixedOf (i : LinstrRM) : List String :=
  match i.1 with
  | .Lopn ds _ _ =>
      instrBases i.1 ++ constArrNames i.1 ++
        match i.2 with
        | .reg _ | .load _ _ => []
        | _ => ds.filterMap fun | .reg d => some d | _ => none
  | .Lcond c _ => opRegNames c
  | .Ligoto t => opRegNames t
  | .LstoreLabel d _ => [d]
  | .Lcall ra _ => ra.toList
  | _ => []

/-- The names `localNames` never renames: the names `fixedOf` gives at some instruction of
    the code; among them every array base of the code. -/
def fixedNames (code : List LinstrRM) : Std.HashSet String :=
  Std.HashSet.ofList (code.flatMap fixedOf)

/-- One instruction of `exposedNames`: the names read before written in the block, and the
    names written in the block; an instruction that is no `Lopn` clears the second. -/
def expStep (st : Std.HashSet String × Std.HashSet String) (i : LinstrRM) :
    Std.HashSet String × Std.HashSet String :=
  match i.1 with
  | .Lopn ds _ ss =>
      let rd := ss.flatMap opRegNames ++ ds.flatMap dstReads
      let x := rd.foldl (fun x n => if st.2.contains n then x else x.insert n) st.1
      (x, ds.foldl (fun w o => match o with | .reg d => w.insert d | _ => w) st.2)
  | _ => (st.1, {})

/-- The names some block of the code reads before it writes them; a block ends at each
    instruction that is no `Lopn`. -/
def exposedNames (code : List LinstrRM) : Std.HashSet String :=
  (code.foldl expStep ({}, {})).1

/-- The name `n` under the current renaming `cur`. -/
def renName (cur : Std.HashMap String String) (n : String) : String := cur.getD n n

/-- The operand with its register names under the renaming `cur`. -/
def renOp (cur : Std.HashMap String String) : LOperand → LOperand
  | .reg r => .reg (renName cur r)
  | .arr b k => .arr (renName cur b) k
  | .arrIdx b x s => .arrIdx (renName cur b) (renName cur x) s
  | op => op

/-- The state of `localNames`: the current renaming and the numbers of fresh names given to
    immediate moves and to other writes. -/
abbrev LocalSt := Std.HashMap String String × Nat × Nat

/-- The destinations of one instruction: a register destination `x` with `ok x` gets the
    fresh name `r<base + nA>` (immediate move) or `r<base + imms + nB>` (other write), recorded
    in the renaming; another destination is renamed by `cur0`, the renaming before the
    instruction. -/
def localDsts (ok : String → Bool) (isImm : Bool) (base imms : Nat)
    (cur0 : Std.HashMap String String) : LocalSt → List LOperand → List LOperand × LocalSt
  | st, [] => ([], st)
  | st, .reg x :: ds =>
      if ok x then
        let y := bodyName (if isImm then base + st.2.1 else base + imms + st.2.2)
        let st' : LocalSt := (st.1.insert x y, if isImm then (st.2.1 + 1, st.2.2)
          else (st.2.1, st.2.2 + 1))
        let r := localDsts ok isImm base imms cur0 st' ds
        (.reg y :: r.1, r.2)
      else
        let r := localDsts ok isImm base imms cur0 st ds
        (.reg x :: r.1, r.2)
  | st, d :: ds =>
      let r := localDsts ok isImm base imms cur0 st ds
      (renOp cur0 d :: r.1, r.2)

/-- The register `c` of an operation `Lopn [.reg c] o (.reg c :: ss)` whose single
    destination is its first source (a flag-only compare `CMP:64 c, [c, s]`, a two-address
    update); `none` otherwise. -/
def tiedDst? : LinstrR → Option String
  | .Lopn [.reg c] _ (.reg c' :: _) => if c = c' then some c else none
  | _ => none

/-- One instruction of `localNames`: an `Lopn` has its sources renamed by the current
    renaming; its destination is renamed by the same renaming when it is its first source
    (`tiedDst?`), and given by `localDsts` otherwise; every other instruction ends the block
    and clears the renaming. -/
def localStep (ok : String → Bool) (base imms : Nat) (st : LocalSt) (i : LinstrRM) :
    LinstrRM × LocalSt :=
  match i.1 with
  | .Lopn ds o ss =>
      if (tiedDst? i.1).isSome then
        ((.Lopn (ds.map (renOp st.1)) o (ss.map (renOp st.1)), i.2), st)
      else
        let r := localDsts ok (immMovDst? i.1).isSome base imms st.1 st ds
        ((.Lopn r.1 o (ss.map (renOp st.1)), i.2), r.2)
  | _ => (i, ({}, st.2))

/-- `localStep` along the code. -/
def localGo (ok : String → Bool) (base imms : Nat) : LocalSt → List LinstrRM → List LinstrRM
  | _, [] => []
  | st, i :: is =>
      let r := localStep ok base imms st i
      r.1 :: localGo ok base imms r.2 is

/-- The names `localNames` renames: body registers `r<k>` that are no name of `fixedNames`
    and no name of `exposedNames`. -/
def localOk (code : List LinstrRM) (n : String) : Bool :=
  (regIdx? n).isSome && !(fixedNames code).contains n && !(exposedNames code).contains n

/-- One instruction of `callExposedNames`: `expStep`, except at the shadow instruction of a
    call (an `Lopn` whose mnemonic starts with `CALL:`), which reads its operands as the only
    instruction of its block and ends that block. -/
def callExpStep (st : Std.HashSet String × Std.HashSet String) (i : LinstrRM) :
    Std.HashSet String × Std.HashSet String :=
  match i.1 with
  | .Lopn _ o ss =>
      if "CALL:".isPrefixOf o then
        ((ss.flatMap opRegNames).foldl (fun x n => x.insert n) st.1, {})
      else expStep st i
  | _ => expStep st i

/-- The names some block of the code reads before it writes them, where a block ends at each
    instruction that is no `Lopn` and at each shadow instruction of a call, and the shadow
    instruction is a block of its own: the blocks of the image check of a calling body, which
    compares the names live at a call by name. A name written before a call and read after it
    is one of them. -/
def callExposedNames (code : List LinstrRM) : Std.HashSet String :=
  (code.foldl callExpStep ({}, {})).1

/-- The names `localNames keep` renames: the names of `localOk` that are no name of `keep`,
    the names read after the code, and no name of `callExposedNames`, the names read after a
    call before they are written again. -/
def localOkK (keep : List String) (code : List LinstrRM) (n : String) : Bool :=
  localOk code n && !(keep.contains n || (callExposedNames code).contains n)

/-- With no name read after the code, `localOkK` is `localOk` without the names read after a
    call before they are written again. -/
@[simp] theorem localOkK_nil (code : List LinstrRM) :
    localOkK [] code = fun n => localOk code n && !(callExposedNames code).contains n := by
  funext n
  simp [localOkK]

/-- **One name for each definition of a block-local register.** A body register `r<k>` that
    is no name of `fixedNames`, no name of `keep` (the names read after the code) and that no
    block reads before it writes it (`exposedNames`) gets a fresh name `r<m>` at each of its
    writes, and the reads up to its next write in the block read that name. The fresh names of
    the immediate moves come first (`freshBase code + n`), so that `movImmTable` has them in its
    range; the names of the other writes follow the number of immediate moves of the code.
    Positions are kept. -/
def localNames (keep : List String) (code : List LinstrRM) : List LinstrRM :=
  localGo (localOkK keep code) (freshBase code)
    (code.filter fun i => (immMovDst? i.1).isSome).length ({}, 0, 0) code

/-- `localNames` with the three name sets of `localOkK` computed once for the code, and not again
    at each register destination: the compiled form (`localNames_eq_localNamesOnce`). -/
def localNamesOnce (keep : List String) (code : List LinstrRM) : List LinstrRM :=
  let fx := fixedNames code
  let ex := exposedNames code
  let cx := callExposedNames code
  localGo (fun n => ((regIdx? n).isSome && !fx.contains n && !ex.contains n) &&
      !(keep.contains n || cx.contains n)) (freshBase code)
    (code.filter fun i => (immMovDst? i.1).isSome).length ({}, 0, 0) code

/-- The compiler uses `localNamesOnce` for `localNames`. -/
@[csimp] theorem localNames_eq_localNamesOnce : @localNames = @localNamesOnce := by
  funext keep code
  rfl

/-- A renaming of one name: the name itself, or a fresh body register name in place of a
    body register name. -/
def NameRen (a b : String) : Prop := b = a ∨ ((regIdx? a).isSome ∧ ∃ m, b = bodyName m)

/-- An operand with its register names renamed by `NameRen`. -/
inductive OpRen : LOperand → LOperand → Prop
  | reg {a b : String} : NameRen a b → OpRen (.reg a) (.reg b)
  | arr {a b : String} {k : Nat} : NameRen a b → OpRen (.arr a k) (.arr b k)
  | arrIdx {a b x y : String} {s : Nat} : NameRen a b → NameRen x y →
      OpRen (.arrIdx a x s) (.arrIdx b y s)
  | imm {c : Nat} : OpRen (.imm c) (.imm c)

/-- **A position-wise renaming of an instruction**: an `Lopn` keeps its mnemonic, its tag and
    the constructors of its operands, whose names are renamed by `NameRen`; every other
    instruction is unchanged. -/
def InstrRen (i j : LinstrRM) : Prop :=
  match i.1 with
  | .Lopn ds o ss => ∃ ds' ss', j = (.Lopn ds' o ss', i.2) ∧
      List.Forall₂ OpRen ds ds' ∧ List.Forall₂ OpRen ss ss'
  | _ => j = i

/-- The renaming maps each name by `NameRen`. -/
def CurOK (cur : Std.HashMap String String) : Prop := ∀ n, NameRen n (renName cur n)

/-- The empty renaming is `CurOK`. -/
theorem curOK_empty : CurOK {} := by
  intro n
  left
  simp [renName]

/-- Renaming a body register name to a fresh body register name keeps `CurOK`. -/
theorem curOK_insert {cur : Std.HashMap String String} (h : CurOK cur) {x : String}
    (hx : (regIdx? x).isSome) (m : Nat) : CurOK (cur.insert x (bodyName m)) := by
  intro n
  unfold renName
  rw [Std.HashMap.getD_insert]
  split
  · rename_i he
    have : x = n := by simpa using he
    subst this
    exact Or.inr ⟨hx, m, rfl⟩
  · exact h n

/-- `renOp` under a `CurOK` renaming is an `OpRen`. -/
theorem opRen_renOp {cur : Std.HashMap String String} (h : CurOK cur) (d : LOperand) :
    OpRen d (renOp cur d) := by
  cases d with
  | reg r => exact OpRen.reg (h r)
  | arr b k => exact OpRen.arr (h b)
  | imm c => exact OpRen.imm
  | arrIdx b x s => exact OpRen.arrIdx (h b) (h x)

/-- `localDsts` renames each destination by `OpRen` and keeps the renaming `CurOK`. -/
theorem localDsts_spec {ok : String → Bool} (hok : ∀ n, ok n → (regIdx? n).isSome)
    (isImm : Bool) (base imms : Nat) {cur0 : Std.HashMap String String} (h0 : CurOK cur0)
    (ds : List LOperand) (st : LocalSt) (hs : CurOK st.1) :
    List.Forall₂ OpRen ds (localDsts ok isImm base imms cur0 st ds).1 ∧
      CurOK (localDsts ok isImm base imms cur0 st ds).2.1 := by
  induction ds generalizing st with
  | nil => exact ⟨List.Forall₂.nil, hs⟩
  | cons d ds ih =>
    cases d with
    | reg x =>
      unfold localDsts
      split
      · rename_i hx
        let st' : LocalSt :=
          (st.1.insert x (bodyName (if isImm then base + st.2.1 else base + imms + st.2.2)),
            if isImm then (st.2.1 + 1, st.2.2) else (st.2.1, st.2.2 + 1))
        obtain ⟨h1, h2⟩ := ih st' (curOK_insert hs (hok x hx) _)
        exact ⟨List.Forall₂.cons (OpRen.reg (Or.inr ⟨hok x hx, _, rfl⟩)) h1, h2⟩
      · obtain ⟨h1, h2⟩ := ih st hs
        exact ⟨List.Forall₂.cons (OpRen.reg (Or.inl rfl)) h1, h2⟩
    | arr b k =>
      obtain ⟨h1, h2⟩ := ih st hs
      exact ⟨List.Forall₂.cons (opRen_renOp h0 _) h1, h2⟩
    | imm c =>
      obtain ⟨h1, h2⟩ := ih st hs
      exact ⟨List.Forall₂.cons (opRen_renOp h0 _) h1, h2⟩
    | arrIdx b x s =>
      obtain ⟨h1, h2⟩ := ih st hs
      exact ⟨List.Forall₂.cons (opRen_renOp h0 _) h1, h2⟩

/-- The sources renamed by a `CurOK` renaming are related by `OpRen`. -/
theorem forall₂_map_renOp {cur : Std.HashMap String String} (h : CurOK cur)
    (ss : List LOperand) : List.Forall₂ OpRen ss (ss.map (renOp cur)) := by
  induction ss with
  | nil => exact List.Forall₂.nil
  | cons s ss ih => exact List.Forall₂.cons (opRen_renOp h s) ih

/-- `localGo` renames each instruction by `InstrRen`. -/
theorem forall₂_localGo {ok : String → Bool} (hok : ∀ n, ok n → (regIdx? n).isSome)
    (base imms : Nat) (l : List LinstrRM) (st : LocalSt) (hs : CurOK st.1) :
    List.Forall₂ InstrRen l (localGo ok base imms st l) := by
  induction l generalizing st with
  | nil => exact List.Forall₂.nil
  | cons i is ih =>
    obtain ⟨i1, t⟩ := i
    unfold localGo localStep
    cases i1 with
    | Lopn ds o ss =>
      simp only
      split
      · exact List.Forall₂.cons ⟨_, _, rfl, forall₂_map_renOp hs ds, forall₂_map_renOp hs ss⟩
          (ih _ hs)
      · obtain ⟨h1, h2⟩ := localDsts_spec hok (immMovDst? (.Lopn ds o ss)).isSome base imms hs
          ds st hs
        exact List.Forall₂.cons ⟨_, _, rfl, h1, forall₂_map_renOp hs ss⟩ (ih _ h2)
    | _ => exact List.Forall₂.cons rfl (ih _ curOK_empty)

/-- **`localNames` renames the code position-wise** (`InstrRen` at each position). -/
theorem forall₂_localNames (keep : List String) (code : List LinstrRM) :
    List.Forall₂ InstrRen code (localNames keep code) :=
  forall₂_localGo
    (fun n h => by simp only [localOkK, localOk, Bool.and_eq_true] at h; exact h.1.1.1)
    _ _ _ _ curOK_empty

/-- `localNames` keeps the length of the code. -/
@[simp] theorem length_localNames (keep : List String) (code : List LinstrRM) :
    (localNames keep code).length = code.length :=
  (forall₂_localNames keep code).length_eq.symm

/-- The empty code is unchanged. -/
@[simp] theorem localNames_nil (keep : List String) : localNames keep [] = [] := by
  simp [localNames, localGo]

/-- **The instruction of `localNames` at position `k` is a renaming of the instruction of the
    code at `k`.** -/
theorem getElem?_localNames {keep : List String} {code : List LinstrRM} {k : Nat}
    {j : LinstrRM} (h : (localNames keep code)[k]? = some j) :
    ∃ i, code[k]? = some i ∧ InstrRen i j :=
  getElem?_of_forall₂ (forall₂_localNames keep code) h

/-- **`localNames` preserves an instruction-wise property stable under `InstrRen`.** -/
theorem forall_localNames {P : LinstrRM → Prop} {keep : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i) (hr : ∀ i j, InstrRen i j → P i → P j) :
    ∀ j ∈ localNames keep code, P j := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := exists_mem_of_forall₂ (forall₂_localNames keep code) hj
  exact hr i j hij (h i hi)

/-! ### Frozen names, array bases and tied destinations of `localNames` -/

/-- An operand with the names of `F` kept at their places and its other names renamed. -/
inductive OpFix (F : String → Prop) : LOperand → LOperand → Prop
  | reg {a b : String} : (F a → b = a) → OpFix F (.reg a) (.reg b)
  | arr {a b : String} {k : Nat} : (F a → b = a) → OpFix F (.arr a k) (.arr b k)
  | arrIdx {a b x y : String} {s : Nat} : (F a → b = a) → (F x → y = x) →
      OpFix F (.arrIdx a x s) (.arrIdx b y s)
  | imm {c : Nat} : OpFix F (.imm c) (.imm c)

/-- **An instruction with the names of `F` kept**: an `Lopn` keeps its mnemonic and its tag,
    and its operands are related by `OpFix F`; every other instruction is unchanged. -/
def InstrFix (F : String → Prop) (i j : LinstrRM) : Prop :=
  match i.1 with
  | .Lopn ds o ss => ∃ ds' ss', j = (.Lopn ds' o ss', i.2) ∧
      List.Forall₂ (OpFix F) ds ds' ∧ List.Forall₂ (OpFix F) ss ss'
  | _ => j = i

/-- **A tied destination stays tied**: an operation `Lopn [.reg c] o (.reg c :: ss)` becomes
    an operation `Lopn [.reg c'] o (.reg c' :: ss')` with the same tag. -/
def TiedRen (i j : LinstrRM) : Prop :=
  ∀ c o ss, i.1 = .Lopn [.reg c] o (.reg c :: ss) →
    ∃ c' ss', j = (.Lopn [.reg c'] o (.reg c' :: ss'), i.2)

/-- **The renaming `localNames` applies to one instruction**: an `InstrRen` that keeps a tied
    destination tied (`TiedRen`) and keeps every array base and every array name of a
    constant-index array write at its place. -/
def LocalRen (i j : LinstrRM) : Prop :=
  InstrRen i j ∧ TiedRen i j ∧ InstrFix (· ∈ instrBases i.1 ++ constArrNames i.1) i j

/-- The renaming maps each name of `F` to itself. -/
def Frozen (F : String → Prop) (cur : Std.HashMap String String) : Prop :=
  ∀ n, F n → renName cur n = n

/-- The empty renaming is `Frozen`. -/
theorem frozen_empty (F : String → Prop) : Frozen F {} := by
  intro n _
  simp [renName]

/-- Renaming a name outside `F` keeps `Frozen F`. -/
theorem frozen_insert {F : String → Prop} {cur : Std.HashMap String String} (h : Frozen F cur)
    {x : String} (hx : ¬ F x) (y : String) : Frozen F (cur.insert x y) := by
  intro n hn
  unfold renName
  rw [Std.HashMap.getD_insert]
  split
  · rename_i he
    have : x = n := by simpa using he
    subst this
    exact absurd hn hx
  · exact h n hn

/-- `OpFix` is monotone in the set of kept names. -/
theorem OpFix.mono {F G : String → Prop} (hGF : ∀ n, G n → F n) {a b : LOperand}
    (h : OpFix F a b) : OpFix G a b := by
  cases h with
  | reg h1 => exact OpFix.reg fun hn => h1 (hGF _ hn)
  | arr h1 => exact OpFix.arr fun hn => h1 (hGF _ hn)
  | arrIdx h1 h2 => exact OpFix.arrIdx (fun hn => h1 (hGF _ hn)) (fun hn => h2 (hGF _ hn))
  | imm => exact OpFix.imm

/-- `InstrFix` is monotone in the set of kept names. -/
theorem instrFix_mono {F G : String → Prop} (hGF : ∀ n, G n → F n) {i j : LinstrRM}
    (h : InstrFix F i j) : InstrFix G i j := by
  obtain ⟨i1, t⟩ := i
  cases i1 with
  | Lopn ds o ss =>
    obtain ⟨ds', ss', rfl, h1, h2⟩ := h
    exact ⟨ds', ss', rfl, h1.imp fun _ _ => OpFix.mono hGF, h2.imp fun _ _ => OpFix.mono hGF⟩
  | _ => exact h

/-- `renOp` under a `Frozen F` renaming is an `OpFix F`. -/
theorem opFix_renOp {F : String → Prop} {cur : Std.HashMap String String} (h : Frozen F cur)
    (d : LOperand) : OpFix F d (renOp cur d) := by
  cases d with
  | reg r => exact OpFix.reg (h r)
  | arr b k => exact OpFix.arr (h b)
  | imm c => exact OpFix.imm
  | arrIdx b x s => exact OpFix.arrIdx (h b) (h x)

/-- The operands renamed by a `Frozen F` renaming are related by `OpFix F`. -/
theorem forall₂_map_renOp_fix {F : String → Prop} {cur : Std.HashMap String String}
    (h : Frozen F cur) (ss : List LOperand) : List.Forall₂ (OpFix F) ss (ss.map (renOp cur)) := by
  induction ss with
  | nil => exact List.Forall₂.nil
  | cons s ss ih => exact List.Forall₂.cons (opFix_renOp h s) ih

/-- `localDsts` keeps the names of `F` when it renames no name of `F`, and keeps the renaming
    `Frozen F`. -/
theorem localDsts_fix {F : String → Prop} {ok : String → Bool} (hok : ∀ n, ok n = true → ¬ F n)
    (isImm : Bool) (base imms : Nat) {cur0 : Std.HashMap String String} (h0 : Frozen F cur0)
    (ds : List LOperand) (st : LocalSt) (hs : Frozen F st.1) :
    List.Forall₂ (OpFix F) ds (localDsts ok isImm base imms cur0 st ds).1 ∧
      Frozen F (localDsts ok isImm base imms cur0 st ds).2.1 := by
  induction ds generalizing st with
  | nil => exact ⟨List.Forall₂.nil, hs⟩
  | cons d ds ih =>
    cases d with
    | reg x =>
      unfold localDsts
      split
      · rename_i hx
        let st' : LocalSt :=
          (st.1.insert x (bodyName (if isImm then base + st.2.1 else base + imms + st.2.2)),
            if isImm then (st.2.1 + 1, st.2.2) else (st.2.1, st.2.2 + 1))
        obtain ⟨h1, h2⟩ := ih st' (frozen_insert hs (hok x hx) _)
        exact ⟨List.Forall₂.cons (OpFix.reg fun hF => absurd hF (hok x hx)) h1, h2⟩
      · obtain ⟨h1, h2⟩ := ih st hs
        exact ⟨List.Forall₂.cons (OpFix.reg fun _ => rfl) h1, h2⟩
    | arr b k =>
      obtain ⟨h1, h2⟩ := ih st hs
      exact ⟨List.Forall₂.cons (opFix_renOp h0 _) h1, h2⟩
    | imm c =>
      obtain ⟨h1, h2⟩ := ih st hs
      exact ⟨List.Forall₂.cons (opFix_renOp h0 _) h1, h2⟩
    | arrIdx b x s =>
      obtain ⟨h1, h2⟩ := ih st hs
      exact ⟨List.Forall₂.cons (opFix_renOp h0 _) h1, h2⟩

/-- `localGo` keeps the names of `F` when it renames no name of `F`, and keeps tied
    destinations tied. -/
theorem forall₂_localGo_fix {F : String → Prop} {ok : String → Bool}
    (hok : ∀ n, ok n = true → ¬ F n) (base imms : Nat) (l : List LinstrRM) (st : LocalSt)
    (hs : Frozen F st.1) :
    List.Forall₂ (fun i j => InstrFix F i j ∧ TiedRen i j) l (localGo ok base imms st l) := by
  induction l generalizing st with
  | nil => exact List.Forall₂.nil
  | cons i is ih =>
    obtain ⟨i1, t⟩ := i
    unfold localGo localStep
    cases i1 with
    | Lopn ds o ss =>
      simp only
      split
      · refine List.Forall₂.cons ⟨⟨_, _, rfl, forall₂_map_renOp_fix hs ds,
          forall₂_map_renOp_fix hs ss⟩, ?_⟩ (ih _ hs)
        intro c o' ss' he
        simp only [LinstrR.Lopn.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨_, _, rfl⟩
      · rename_i htd
        obtain ⟨h1, h2⟩ := localDsts_fix hok (immMovDst? (.Lopn ds o ss)).isSome base imms hs
          ds st hs
        refine List.Forall₂.cons ⟨⟨_, _, rfl, h1, forall₂_map_renOp_fix hs ss⟩, ?_⟩ (ih _ h2)
        intro c o' ss' he
        simp only [LinstrR.Lopn.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        simp [tiedDst?] at htd
    | _ => exact List.Forall₂.cons ⟨rfl, fun c o ss he => by simp at he⟩ (ih _ (frozen_empty F))

/-- A name of `fixedOf` at an instruction of the code is a name of `fixedNames`. -/
theorem mem_fixedNames {code : List LinstrRM} {i : LinstrRM} (hi : i ∈ code) {n : String}
    (hn : n ∈ fixedOf i) : n ∈ fixedNames code := by
  simp only [fixedNames, Std.HashSet.mem_ofList, List.contains_iff_mem]
  exact List.mem_flatMap.mpr ⟨i, hi, hn⟩

/-- Every array base of an instruction is a name of `fixedOf`. -/
theorem mem_fixedOf_of_instrBases {i : LinstrRM} {n : String} (hn : n ∈ instrBases i.1) :
    n ∈ fixedOf i := by
  obtain ⟨i1, t⟩ := i
  cases i1 <;> simp only [instrBases, List.not_mem_nil] at hn
  simp only [fixedOf, instrBases, List.mem_append]
  exact Or.inl (Or.inl hn)

/-- Every array base and every array name of a constant-index array write of an instruction is
    a name of `fixedOf`. -/
theorem mem_fixedOf_of_fixed {i : LinstrRM} {n : String}
    (hn : n ∈ instrBases i.1 ++ constArrNames i.1) : n ∈ fixedOf i := by
  obtain ⟨i1, t⟩ := i
  cases i1 <;> simp only [instrBases, constArrNames, List.not_mem_nil, List.append_nil] at hn
  simp only [fixedOf, instrBases, List.mem_append] at hn ⊢
  rcases hn with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

/-- **The frozen names of `localNames`**: every name of `fixedNames code` and every name of
    `keep` is mapped to itself at every instruction of `localNames keep code`, and tied
    destinations stay tied. -/
theorem forall₂_localNames_fix (keep : List String) (code : List LinstrRM) :
    List.Forall₂
      (fun i j => InstrFix (fun n => n ∈ fixedNames code ∨ n ∈ keep) i j ∧ TiedRen i j) code
      (localNames keep code) :=
  forall₂_localGo_fix (fun n h hF => by rcases hF with hF | hF <;> simp_all [localOkK, localOk])
    _ _ _ _ (frozen_empty _)

/-- Two position-wise relations of the same lists, with the left element in the list, give a
    third one. -/
theorem forall₂_of_forall₂_mem {β γ : Type} {R S T : β → γ → Prop} {l : List β}
    {l' : List γ} (h1 : List.Forall₂ R l l') (h2 : List.Forall₂ S l l')
    (h : ∀ a ∈ l, ∀ b, R a b → S a b → T a b) : List.Forall₂ T l l' := by
  induction l generalizing l' with
  | nil => cases h1; exact List.Forall₂.nil
  | cons a l ih =>
    cases h1 with
    | cons hr h1' =>
      cases h2 with
      | cons hs h2' =>
        exact List.Forall₂.cons (h a (by simp) _ hr hs)
          (ih h1' h2' fun a' ha' b => h a' (by simp [ha']) b)

/-- **`localNames` renames the code position-wise by `LocalRen`.** -/
theorem forall₂_localNames' (keep : List String) (code : List LinstrRM) :
    List.Forall₂ LocalRen code (localNames keep code) :=
  forall₂_of_forall₂_mem (forall₂_localNames keep code) (forall₂_localNames_fix keep code)
    fun _ hi _ h1 h2 => ⟨h1, h2.2,
      instrFix_mono (fun _ hn => Or.inl (mem_fixedNames hi (mem_fixedOf_of_fixed hn))) h2.1⟩

/-- The instruction of `localNames` at position `k` is a `LocalRen` of the instruction of the
    code at `k`. -/
theorem getElem?_localNames' {keep : List String} {code : List LinstrRM} {k : Nat}
    {j : LinstrRM} (h : (localNames keep code)[k]? = some j) :
    ∃ i, code[k]? = some i ∧ LocalRen i j :=
  getElem?_of_forall₂ (forall₂_localNames' keep code) h

/-- **`localNames` preserves an instruction-wise property stable under `LocalRen`.** -/
theorem forall_localNames' {P : LinstrRM → Prop} {keep : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i) (hr : ∀ i j, LocalRen i j → P i → P j) :
    ∀ j ∈ localNames keep code, P j := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := exists_mem_of_forall₂ (forall₂_localNames' keep code) hj
  exact hr i j hij (h i hi)

/-- Operand lists related by `OpFix G` have the same array bases when `G` holds of every array
    base of the left list. -/
theorem forall₂_opFix_bases {G : String → Prop} {l l' : List LOperand}
    (h : List.Forall₂ (OpFix G) l l') (hG : ∀ n ∈ l.flatMap opBases, G n) :
    l'.flatMap opBases = l.flatMap opBases := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    simp only [List.flatMap_cons, List.mem_append] at hG ⊢
    rw [ih fun n hn => hG n (Or.inr hn)]
    congr 1
    cases ho with
    | reg _ => rfl
    | arr h1 => simp only [opBases] at hG ⊢; rw [h1 (hG _ (Or.inl (by simp)))]
    | arrIdx h1 _ => simp only [opBases] at hG ⊢; rw [h1 (hG _ (Or.inl (by simp)))]
    | imm => rfl

/-- **A `LocalRen` keeps the array bases of the instruction.** -/
theorem localRen_instrBases {i j : LinstrRM} (h : LocalRen i j) :
    instrBases j.1 = instrBases i.1 := by
  obtain ⟨i1, t⟩ := i
  obtain ⟨-, -, hf⟩ := h
  replace hf := instrFix_mono (G := (· ∈ instrBases i1)) (fun _ hn => List.mem_append_left _ hn) hf
  cases i1 with
  | Lopn ds o ss =>
    obtain ⟨ds', ss', rfl, h1, h2⟩ := hf
    simp only [instrBases, List.flatMap_append] at *
    rw [forall₂_opFix_bases h1 fun n hn => List.mem_append_left _ hn,
      forall₂_opFix_bases h2 fun n hn => List.mem_append_right _ hn]
  | _ => rw [hf]

/-- **A `LocalRen` keeps the base of a leading SIB source, and a destination equal to that
    base** (the form of a store that writes its own base). -/
theorem localRen_arrIdx_head {i j : LinstrRM} (h : LocalRen i j) {ds : List LOperand}
    {o b x : String} {s : Nat} {rest : List LOperand}
    (hi : i.1 = .Lopn ds o (.arrIdx b x s :: rest)) :
    ∃ ds' y rest', j = (.Lopn ds' o (.arrIdx b y s :: rest'), i.2) ∧
      (ds = [.reg b] → ds' = [.reg b]) := by
  obtain ⟨-, -, hf⟩ := h
  have hb : b ∈ instrBases (.Lopn ds o (.arrIdx b x s :: rest)) ++
      constArrNames (.Lopn ds o (.arrIdx b x s :: rest)) :=
    List.mem_append_left _ (by simp [instrBases, opBases])
  unfold InstrFix at hf
  rw [hi] at hf
  obtain ⟨ds', ss', rfl, h1, h2⟩ := hf
  cases h2 with
  | cons ho _ =>
    cases ho with
    | arrIdx hb' _ =>
      rw [hb' hb]
      refine ⟨ds', _, _, rfl, fun hd => ?_⟩
      subst hd
      cases h1 with
      | cons hr hn =>
        cases hn
        cases hr with
        | reg hr => rw [hr hb]

/-- **A `LocalRen` keeps the array names of the constant-index array writes**: the destination
    of a `ZEROARR` and the base register of a `STOREIMM`. -/
theorem localRen_constArr {i j : LinstrRM} (h : LocalRen i j) {ds : List LOperand} {o : String}
    {ss : List LOperand} (hi : i.1 = .Lopn ds o ss) :
    ∃ ds' ss', j = (.Lopn ds' o ss', i.2) ∧
      (o = "ZEROARR" → ∀ b, ds = [.reg b] → ds' = [.reg b]) ∧
      (o = "STOREIMM" → ∀ b rest, ss = .reg b :: rest → ∃ rest', ss' = .reg b :: rest') := by
  obtain ⟨-, -, hf⟩ := h
  unfold InstrFix at hf
  rw [hi] at hf
  obtain ⟨ds', ss', rfl, h1, h2⟩ := hf
  refine ⟨ds', ss', rfl, fun ho b hd => ?_, fun ho b rest hs => ?_⟩
  · subst ho hd
    cases h1 with
    | cons hr hn =>
      cases hn
      cases hr with
      | reg hr => rw [hr (by simp [constArrNames])]
  · subst ho hs
    cases h2 with
    | cons hr hn =>
      cases hr with
      | reg hr =>
        rw [hr (by simp [constArrNames])]
        exact ⟨_, rfl⟩

/-- **A `LocalRen` keeps a tied destination tied**, with the further sources renamed by
    `OpRen` (the form `CMP:64 c, [c, s]` of a flag-only compare). -/
theorem localRen_tied {i j : LinstrRM} (h : LocalRen i j) {c o : String}
    {ss : List LOperand} (hi : i.1 = .Lopn [.reg c] o (.reg c :: ss)) :
    ∃ c' ss', j = (.Lopn [.reg c'] o (.reg c' :: ss'), i.2) ∧ NameRen c c' ∧
      List.Forall₂ OpRen ss ss' := by
  obtain ⟨hr, ht, -⟩ := h
  obtain ⟨c', ss', rfl⟩ := ht c o ss hi
  unfold InstrRen at hr
  rw [hi] at hr
  obtain ⟨ds', ss'', he, -, h2⟩ := hr
  simp only [Prod.mk.injEq, LinstrR.Lopn.injEq] at he
  obtain ⟨⟨-, -, rfl⟩, -⟩ := he
  cases h2 with
  | cons ho h2' =>
    cases ho with
    | reg hn => exact ⟨c', ss', rfl, hn, h2'⟩

/-! ### Support lemmas on the renamings and the instruction forms -/

/-- A `NameRen` of a name that is no body register name is the identity. -/
theorem nameRen_eq_of_regIdx_none {a b : String} (h : NameRen a b) (ha : regIdx? a = none) :
    b = a := by
  rcases h with h | ⟨h1, -⟩
  · exact h
  · simp [ha] at h1

/-- An `InstrRen` of an operation renames its operands by `OpRen` and keeps the mnemonic and
    the tag. -/
theorem instrRen_lopn {i j : LinstrRM} {ds : List LOperand} {o : String} {ss : List LOperand}
    (h : InstrRen i j) (hi : i.1 = .Lopn ds o ss) :
    ∃ ds' ss', j = (.Lopn ds' o ss', i.2) ∧ List.Forall₂ OpRen ds ds' ∧
      List.Forall₂ OpRen ss ss' := by
  unfold InstrRen at h
  rw [hi] at h
  exact h

/-- An `InstrRen` of an instruction that is no operation is the identity. -/
theorem instrRen_nonLopn {i j : LinstrRM} (h : InstrRen i j)
    (hi : ∀ ds o ss, i.1 ≠ .Lopn ds o ss) : j = i := by
  unfold InstrRen at h
  split at h
  · rename_i ds o ss he
    exact absurd he (hi ds o ss)
  · exact h

/-- An `OpRen`-renamed operand list has a SIB element only where the list had one, with the
    same scale; the base is renamed by `NameRen`. -/
theorem forall₂_opRen_arrIdx {l l' : List LOperand} (h : List.Forall₂ OpRen l l')
    {b y : String} {s : Nat} (hm : LOperand.arrIdx b y s ∈ l') :
    ∃ b0 y0, LOperand.arrIdx b0 y0 s ∈ l ∧ NameRen b0 b := by
  induction h with
  | nil => simp at hm
  | cons ho _ ih =>
    rcases List.mem_cons.mp hm with he | hm
    · cases ho <;> simp only [reduceCtorEq, LOperand.arrIdx.injEq] at he
      rename_i a' b' x' y' s' h1 _
      obtain ⟨rfl, -, rfl⟩ := he
      exact ⟨a', x', List.mem_cons_self, h1⟩
    · obtain ⟨b0, y0, h0, h1⟩ := ih hm
      exact ⟨b0, y0, List.mem_cons_of_mem _ h0, h1⟩

/-- An `OpRen`-renamed operand list has a compile-time array element only where the list had
    one. -/
theorem forall₂_opRen_arr {l l' : List LOperand} (h : List.Forall₂ OpRen l l')
    (hl : ∀ o ∈ l, ∀ b k, o ≠ .arr b k) : ∀ o ∈ l', ∀ b k, o ≠ .arr b k := by
  induction h with
  | nil => simp
  | cons ho _ ih =>
    intro o ho' b k he
    rcases List.mem_cons.mp ho' with rfl | ho'
    · cases ho <;> simp only [reduceCtorEq, LOperand.arr.injEq] at he
      rename_i a' b' k' _
      obtain ⟨-, rfl⟩ := he
      exact hl _ List.mem_cons_self a' k' rfl
    · exact ih (fun o' ho'' => hl o' (List.mem_cons_of_mem _ ho'')) o ho' b k he

/-- `renameDst` replaces the register of a single-register operation, and is the identity on
    every other instruction. -/
theorem renameDst_cases (y : String) (d : LinstrRM) :
    (∃ x opn srcs, d.1 = .Lopn [.reg x] opn srcs ∧
        renameDst y d = (.Lopn [.reg y] opn srcs, d.2)) ∨ renameDst y d = d := by
  obtain ⟨w, t⟩ := d
  unfold renameDst
  split
  · grind
  · exact Or.inr rfl

/-- `withIdxReg` replaces the index register of a leading SIB source, and is the identity on
    every other instruction. -/
theorem withIdxReg_cases (y : String) (w : LinstrR) :
    (∃ ds opn b x s rest, w = .Lopn ds opn (.arrIdx b x s :: rest) ∧
      withIdxReg y w = .Lopn ds opn (.arrIdx b y s :: rest)) ∨ withIdxReg y w = w := by
  unfold withIdxReg
  split
  · exact Or.inl ⟨_, _, _, _, _, _, rfl, rfl⟩
  · exact Or.inr rfl

/-- An indexed access is a `LOADIDX` or a `STOREIDX`. -/
theorem idxReg_opn {w : LinstrR} {x : String} (h : idxReg? w = some x) :
    ∃ ds o ss, w = .Lopn ds o ss ∧ (o = "LOADIDX" ∨ o = "STOREIDX") := by
  unfold idxReg? at h
  split at h
  · split_ifs at h with h1
    exact ⟨_, _, _, rfl, Or.inl h1⟩
  · split_ifs at h with h1
    exact ⟨_, _, _, rfl, Or.inr h1⟩
  · cases h

/-- An indexed access of `idxReg?` reads its index in its leading array operand. -/
theorem idxReg?_eq_some {w : LinstrR} {x : String} (h : idxReg? w = some x) :
    ∃ d opn b s rest, w = .Lopn [.reg d] opn (.arrIdx b x s :: rest) := by
  unfold idxReg? at h
  split at h
  · split_ifs at h; cases h; exact ⟨_, _, _, _, [], rfl⟩
  · split_ifs at h; cases h; exact ⟨_, _, _, _, _, rfl⟩
  · cases h

/-- An immediate move has a single register destination and a single immediate source. -/
theorem immMovDst_form {w : LinstrR} (h : (immMovDst? w).isSome) :
    ∃ x opn c, w = .Lopn [.reg x] opn [.imm c] := by
  unfold immMovDst? at h
  split at h
  · rename_i x opn c
    exact ⟨x, opn, c, rfl⟩
  · simp at h

/-- An immediate move has a width-stripped mnemonic `MOV`. -/
theorem immMovDst_mn {w : LinstrR} (h : (immMovDst? w).isSome) :
    ∃ x opn c, w = .Lopn [.reg x] opn [.imm c] ∧ stripWidthTag opn = "MOV" := by
  unfold immMovDst? at h
  split at h
  · rename_i x opn c
    by_cases hc : stripWidthTag opn = "MOV"
    · exact ⟨x, opn, c, rfl, hc⟩
    · simp [hc] at h
  · simp at h

/-- The renaming of a name is the name, or the value of the name in the renaming. -/
theorem renName_cases (cur : Std.HashMap String String) (n : String) :
    (cur[n]? = none ∧ renName cur n = n) ∨ cur[n]? = some (renName cur n) := by
  unfold renName
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : cur[n]? <;> simp

/-- The names of `foldl` of conditional insertions. -/
theorem mem_foldl_insRd (W : Std.HashSet String) (rd : List String) (X : Std.HashSet String)
    (n : String) :
    n ∈ rd.foldl (fun x n => if W.contains n then x else x.insert n) X ↔
      n ∈ X ∨ (n ∈ rd ∧ n ∉ W) := by
  induction rd generalizing X with
  | nil => simp
  | cons a rd ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split <;> rw [ih] <;> grind

/-- The names of `foldl` of the insertions of the register destinations. -/
theorem mem_foldl_insReg (ds : List LOperand) (W : Std.HashSet String) (n : String) :
    n ∈ ds.foldl (fun w o => match o with | .reg d => w.insert d | _ => w) W ↔
      n ∈ W ∨ LOperand.reg n ∈ ds := by
  induction ds generalizing W with
  | nil => simp
  | cons o ds ih =>
    simp only [List.foldl_cons, List.mem_cons]
    cases o <;> rw [ih] <;> grind

/-- The first component of `expStep` along a code only grows. -/
theorem mem_foldl_expStep (l : List LinstrRM) (st : Std.HashSet String × Std.HashSet String)
    {n : String} (h : n ∈ st.1) : n ∈ (l.foldl expStep st).1 := by
  induction l generalizing st with
  | nil => exact h
  | cons i l ih =>
    refine ih _ ?_
    unfold expStep
    split
    · exact (mem_foldl_insRd _ _ _ _).mpr (Or.inl h)
    · exact h

section LocalDsts

variable (ok : String → Bool) (isImm : Bool) (base imms : Nat)
  (cur0 : Std.HashMap String String)

/-- The renaming after `localDsts` maps a name to its value before, or to a fresh destination
    of the output when the name is renamed. -/
theorem localDsts_lookup (ds : List LOperand) (st : LocalSt) (n v : String)
    (h : (localDsts ok isImm base imms cur0 st ds).2.1[n]? = some v) :
    st.1[n]? = some v ∨
      (ok n = true ∧ LOperand.reg v ∈ (localDsts ok isImm base imms cur0 st ds).1) := by
  induction ds generalizing st with
  | nil => exact Or.inl h
  | cons d ds ih =>
    cases d with
    | reg x =>
      unfold localDsts at h ⊢
      split at h
      · rename_i hx
        rcases ih _ h with h1 | ⟨h1, h2⟩
        · simp only [Std.HashMap.getElem?_insert] at h1
          split at h1
          · rename_i he
            have : x = n := by simpa using he
            subst this
            simp only [Option.some.injEq] at h1
            subst h1
            simp [hx]
          · exact Or.inl h1
        · simp only [hx, ↓reduceIte, List.mem_cons]
          exact Or.inr ⟨h1, Or.inr h2⟩
      · rename_i hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rcases ih _ h with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Or.inr h2⟩
    | arr b k =>
      rcases ih _ h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by simp [localDsts, h2]⟩
    | imm c =>
      rcases ih _ h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by simp [localDsts, h2]⟩
    | arrIdx b x s =>
      rcases ih _ h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, by simp [localDsts, h2]⟩

/-- The renaming after `localDsts` has the names of the renaming before and the renamed
    register destinations. -/
theorem localDsts_contains (ds : List LOperand) (st : LocalSt) (n : String)
    (h : st.1.contains n = true ∨ (LOperand.reg n ∈ ds ∧ ok n = true)) :
    (localDsts ok isImm base imms cur0 st ds).2.1.contains n = true := by
  induction ds generalizing st with
  | nil => grind only [← List.not_mem_nil, localDsts.eq_def]
  | cons d ds ih =>
    cases d with
    | reg x =>
      unfold localDsts
      split
      · rename_i hx
        refine ih _ ?_
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl (by simp [h])
        · simp only [List.mem_cons, LOperand.reg.injEq] at h1
          rcases h1 with rfl | h1
          · exact Or.inl (by simp)
          · exact Or.inr ⟨h1, h2⟩
      · rename_i hx
        refine ih _ ?_
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · simp only [List.mem_cons, LOperand.reg.injEq] at h1
          rcases h1 with rfl | h1
          · simp [h2] at hx
          · exact Or.inr ⟨h1, h2⟩
    | arr b k =>
      refine ih _ ?_
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by simpa using h1, h2⟩
    | imm c =>
      refine ih _ ?_
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by simpa using h1, h2⟩
    | arrIdx b x s =>
      refine ih _ ?_
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by simpa using h1, h2⟩

end LocalDsts

/-! ## `rematReach`: rematerialization at the reaching definition -/

/-- The liveness instruction reading the register `x`. -/
def idxPin (x : String) : LinstrRM :=
  (.Lopn [.reg "%livepin"] "LIVEPIN" [.reg x], .reg none)

/-- The first instruction of `rpre` (the instructions before a position, nearest first) that
    writes the register `x`, searched as far as the first instruction that is a call or no
    `Lopn`. The segment check cuts the code at a call and knows no constants after it. -/
def reachBack (x : String) : List LinstrRM → Option LinstrRM
  | [] => none
  | i :: rest =>
      match i.1 with
      | .Lopn ds o _ =>
          if "CALL:".isPrefixOf o then none
          else if ds.any (fun | .reg d => d == x | _ => false) then some i else reachBack x rest
      | _ => none

/-- The index register `x` of the access `i` with the immediate move that reaches it, when
    the access does not write `x` (the liveness instruction after it then reads the index the
    access read), the code writes `x` more than once (table `tbl`) and the last write of `x`
    before the access in its block (`rpre`, nearest first) is that immediate move. -/
def reachImm? (tbl : Std.HashMap String (Nat × Option LinstrRM)) (rpre : List LinstrRM)
    (i : LinstrRM) : Option (String × LinstrRM) :=
  (idxReg? i.1).bind fun x =>
    if (regWrites i.1).contains x then none else
    match tbl[x]? with
    | some (1, _) => none
    | _ => ((reachBack x rpre).filter fun d => (immMovDst? d.1).isSome).map fun d => (x, d)

/-- The segments of `rematReach` from the `n`-th fresh name on, `rpre` the instructions
    before, nearest first. -/
def rematReachGo (tbl : Std.HashMap String (Nat × Option LinstrRM)) (base : Nat) :
    Nat → List LinstrRM → List LinstrRM → List (List LinstrRM)
  | _, _, [] => []
  | n, rpre, i :: rest =>
      match reachImm? tbl rpre i with
      | some (x, d) =>
          [renameDst (bodyName (base + n)) d, (withIdxReg (bodyName (base + n)) i.1, i.2),
            idxPin x] :: rematReachGo tbl base (n + 1) (i :: rpre) rest
      | none => [i] :: rematReachGo tbl base n (i :: rpre) rest

/-- The segments of `rematReach`, one per instruction of the code. -/
def rematReachSegs (code : List LinstrRM) : List (List LinstrRM) :=
  rematReachGo (rematTable code) (freshBase code) 0 [] code

/-- **Rematerialization at the reaching definition.** For each indexed access whose index
    register `x` the code writes more than once and whose last write before the access, in
    the block of the access, is an immediate move: a copy of that move into the fresh body
    register `r<freshBase code + n>` (`n` the number of copies before it) directly before the
    access, the access reading the fresh register, and a liveness instruction reading `x`
    after it. -/
def rematReach (code : List LinstrRM) : List LinstrRM := (rematReachSegs code).flatten

/-- The position map of `rematReach`: the position in the code of each output
    instruction. -/
def rematReachPos (code : List LinstrRM) : List Nat := segPos (rematReachSegs code)

/-- The segment of `rematReach` at the instruction `i`: `i` itself, or the copy of an
    immediate move of the code into `r<m>`, the access `i` reading `r<m>`, and the liveness
    instruction of its index. -/
def ReachSeg (code : List LinstrRM) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [i] ∨ ∃ x d m, idxReg? i.1 = some x ∧ d ∈ code ∧ (immMovDst? d.1).isSome ∧
    s = [renameDst (bodyName m) d, (withIdxReg (bodyName m) i.1, i.2), idxPin x]

/-- The write `reachBack` finds is an instruction of the searched list. -/
theorem mem_of_reachBack {x : String} {rpre : List LinstrRM} {d : LinstrRM}
    (h : reachBack x rpre = some d) : d ∈ rpre := by
  induction rpre with
  | nil => simp [reachBack] at h
  | cons i rest ih =>
    unfold reachBack at h
    split at h
    · split_ifs at h
      · cases h; simp
      · exact List.mem_cons_of_mem _ (ih h)
    · cases h

/-- **A site of `reachImm?` is an indexed access with index `x` that the access does not
    write**, reached by an immediate move of the searched instructions. -/
theorem reachImm?_eq_some_regWrites {tbl : Std.HashMap String (Nat × Option LinstrRM)}
    {rpre : List LinstrRM} {i : LinstrRM} {x : String} {d : LinstrRM}
    (h : reachImm? tbl rpre i = some (x, d)) :
    idxReg? i.1 = some x ∧ x ∉ regWrites i.1 ∧ d ∈ rpre ∧ (immMovDst? d.1).isSome := by
  unfold reachImm? at h
  cases hx : idxReg? i.1 with
  | none => simp [hx] at h
  | some y =>
    simp only [hx, Option.bind_some] at h
    split_ifs at h with hw
    have hw' : y ∉ regWrites i.1 := by simpa using hw
    revert h
    split
    · intro h; cases h
    · intro h
      cases hr : reachBack y rpre with
      | none => simp [hr] at h
      | some e =>
        simp only [hr, Option.filter_some] at h
        split_ifs at h with hi
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, hw', mem_of_reachBack hr, hi⟩
        · simp at h

/-- A site of `reachImm?` is an indexed access with index `x`, reached by an immediate move
    of the searched instructions. -/
theorem reachImm?_eq_some {tbl : Std.HashMap String (Nat × Option LinstrRM)}
    {rpre : List LinstrRM} {i : LinstrRM} {x : String} {d : LinstrRM}
    (h : reachImm? tbl rpre i = some (x, d)) :
    idxReg? i.1 = some x ∧ d ∈ rpre ∧ (immMovDst? d.1).isSome := by
  obtain ⟨h1, -, h3, h4⟩ := reachImm?_eq_some_regWrites h
  exact ⟨h1, h3, h4⟩

/-- The segment of `rematReach` at the instruction `i` (`ReachSeg`), with an index register
    that the access `i` does not write, so that the liveness instruction after the access
    reads the index the access read. -/
def ReachSegW (code : List LinstrRM) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [i] ∨ ∃ x d m, idxReg? i.1 = some x ∧ x ∉ regWrites i.1 ∧ d ∈ code ∧
    (immMovDst? d.1).isSome ∧
    s = [renameDst (bodyName m) d, (withIdxReg (bodyName m) i.1, i.2), idxPin x]

/-- A `ReachSegW` is a `ReachSeg`. -/
theorem ReachSegW.reachSeg {code : List LinstrRM} {i : LinstrRM} {s : List LinstrRM}
    (h : ReachSegW code i s) : ReachSeg code i s := by
  rcases h with h | ⟨x, d, m, h1, -, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, d, m, h1, h3, h4, h5⟩

/-- Each segment of `rematReachGo` is a `ReachSegW` of its instruction, when the instructions
    before and the remaining instructions belong to `code`. -/
theorem forall₂_rematReachGoW (code : List LinstrRM)
    (tbl : Std.HashMap String (Nat × Option LinstrRM)) (base n : Nat) (rpre l : List LinstrRM)
    (hpre : ∀ d ∈ rpre, d ∈ code) (hl : ∀ d ∈ l, d ∈ code) :
    List.Forall₂ (ReachSegW code) l (rematReachGo tbl base n rpre l) := by
  induction l generalizing n rpre with
  | nil => exact List.Forall₂.nil
  | cons i rest ih =>
    have hpre' : ∀ d ∈ i :: rpre, d ∈ code := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hl d (by simp)
      · exact hpre d hd
    have hl' : ∀ d ∈ rest, d ∈ code := fun d hd => hl d (by simp [hd])
    unfold rematReachGo
    split
    · rename_i x d hxd
      obtain ⟨h1, h0, h2, h3⟩ := reachImm?_eq_some_regWrites hxd
      exact List.Forall₂.cons (Or.inr ⟨x, d, base + n, h1, h0, hpre d h2, h3, rfl⟩)
        (ih _ _ hpre' hl')
    · exact List.Forall₂.cons (Or.inl rfl) (ih _ _ hpre' hl')

/-- **Each segment of `rematReach` is a `ReachSegW` of the instruction at its position**: an
    access that writes its own index register is left unchanged. -/
theorem forall₂_rematReachSegsW (code : List LinstrRM) :
    List.Forall₂ (ReachSegW code) code (rematReachSegs code) :=
  forall₂_rematReachGoW code _ _ _ _ _ (by simp) (fun _ h => h)

/-- Each segment of `rematReachGo` is a `ReachSeg` of its instruction, when the instructions
    before and the remaining instructions belong to `code`. -/
theorem forall₂_rematReachGo (code : List LinstrRM)
    (tbl : Std.HashMap String (Nat × Option LinstrRM)) (base n : Nat) (rpre l : List LinstrRM)
    (hpre : ∀ d ∈ rpre, d ∈ code) (hl : ∀ d ∈ l, d ∈ code) :
    List.Forall₂ (ReachSeg code) l (rematReachGo tbl base n rpre l) :=
  (forall₂_rematReachGoW code tbl base n rpre l hpre hl).imp fun _ _ h => h.reachSeg

/-- **Each segment of `rematReach` is a `ReachSeg` of the instruction at its position.** -/
theorem forall₂_rematReachSegs (code : List LinstrRM) :
    List.Forall₂ (ReachSeg code) code (rematReachSegs code) :=
  forall₂_rematReachGo code _ _ _ _ _ (by simp) (fun _ h => h)

/-- The empty code is unchanged (unfolding of `rematReach` at `[]`). -/
@[simp] theorem rematReach_nil : rematReach [] = [] := rfl

/-- Where no access is a site of `reachImm?`, every segment of `rematReachGo` is its
    instruction. -/
theorem rematReachGo_eq_self (tbl : Std.HashMap String (Nat × Option LinstrRM)) (base n : Nat)
    (rpre l : List LinstrRM)
    (h : ∀ k (hk : k < l.length), reachImm? tbl ((l.take k).reverse ++ rpre) l[k] = none) :
    rematReachGo tbl base n rpre l = l.map ([·]) := by
  induction l generalizing n rpre with
  | nil => rfl
  | cons i rest ih =>
    have h0 : reachImm? tbl rpre i = none := by
      have := h 0 (by simp)
      simpa only [List.take_zero, List.reverse_nil, List.nil_append,
        List.getElem_cons_zero] using this
    unfold rematReachGo
    rw [h0]
    simp only [List.map_cons]
    rw [ih]
    intro k hk
    have := h (k + 1) (by simpa using hk)
    simpa using this

/-- **Code in which no indexed access is reached by an immediate move of `reachImm?` is
    unchanged**: in particular code that writes each index register once. -/
theorem rematReach_eq_self (code : List LinstrRM)
    (h : ∀ k (hk : k < code.length),
      reachImm? (rematTable code) (code.take k).reverse code[k] = none) :
    rematReach code = code := by
  rw [rematReach, rematReachSegs, rematReachGo_eq_self _ _ _ _ _ (by simpa using h),
    ← List.flatMap_def]
  exact List.flatMap_singleton' code

/-- **Code with no indexed access is unchanged.** -/
theorem rematReach_eq_self_of_idxReg (code : List LinstrRM)
    (h : ∀ i ∈ code, idxReg? i.1 = none) : rematReach code = code :=
  rematReach_eq_self code fun k hk => by
    simp [reachImm?, h _ (List.getElem_mem hk)]

/-- **An instruction of `rematReach` is an instruction of the code, a copy of an immediate
    move of the code into a fresh name, an indexed access of the code reading a fresh name,
    or a liveness instruction.** -/
theorem mem_rematReach {code : List LinstrRM} {i : LinstrRM} (h : i ∈ rematReach code) :
    i ∈ code ∨
      (∃ d ∈ code, ∃ m, (immMovDst? d.1).isSome ∧ i = renameDst (bodyName m) d) ∨
      (∃ j ∈ code, ∃ x m, idxReg? j.1 = some x ∧ i = (withIdxReg (bodyName m) j.1, j.2)) ∨
      ∃ x, i = idxPin x := by
  obtain ⟨s, hs, his⟩ := List.mem_flatten.mp h
  obtain ⟨j, hj, hr⟩ := exists_mem_of_forall₂ (forall₂_rematReachSegs code) hs
  rcases hr with rfl | ⟨x, d, m, h1, h2, h3, rfl⟩
  · exact Or.inl (by rw [List.mem_singleton.mp his]; exact hj)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at his
    rcases his with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨d, h2, m, h3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, x, m, h1, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))

/-- **`rematReach` preserves an instruction-wise property** that holds of the copy of an
    immediate move, of an indexed access with another index register and of the liveness
    instructions. -/
theorem forall_rematReach {P : LinstrRM → Prop} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i)
    (hd : ∀ d m, P d → (immMovDst? d.1).isSome → P (renameDst (bodyName m) d))
    (ha : ∀ j x m, P j → idxReg? j.1 = some x → P (withIdxReg (bodyName m) j.1, j.2))
    (hp : ∀ x, P (idxPin x)) : ∀ i ∈ rematReach code, P i := by
  intro i hi
  rcases mem_rematReach hi with hi | ⟨d, hd', m, h3, rfl⟩ | ⟨j, hj, x, m, h1, rfl⟩ | ⟨x, rfl⟩
  · exact h i hi
  · exact hd d m (h d hd') h3
  · exact ha j x m (h j hj) h1
  · exact hp x

/-- An instruction of `rematReach` is an instruction of the code, a copy of an immediate move
    of the code into a fresh name, an indexed access of the code reading a fresh name, or the
    liveness instruction of the index of an indexed access of the code that does not write
    its index. -/
theorem mem_rematReach' {code : List LinstrRM} {i : LinstrRM} (h : i ∈ rematReach code) :
    i ∈ code ∨
      (∃ d ∈ code, ∃ m, (immMovDst? d.1).isSome ∧ i = renameDst (bodyName m) d) ∨
      (∃ j ∈ code, ∃ x m, idxReg? j.1 = some x ∧ i = (withIdxReg (bodyName m) j.1, j.2)) ∨
      ∃ j ∈ code, ∃ x, idxReg? j.1 = some x ∧ x ∉ regWrites j.1 ∧ i = idxPin x := by
  obtain ⟨s, hs, his⟩ := List.mem_flatten.mp h
  obtain ⟨j, hj, hr⟩ := exists_mem_of_forall₂ (forall₂_rematReachSegsW code) hs
  rcases hr with rfl | ⟨x, d, m, h1, h0, h2, h3, rfl⟩
  · exact Or.inl (by rw [List.mem_singleton.mp his]; exact hj)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at his
    rcases his with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨d, h2, m, h3, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, x, m, h1, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, x, h1, h0, rfl⟩))

/-- `rematReach` preserves an instruction-wise property that holds of the copy of an immediate
    move, of an indexed access with another index register, and of the liveness instruction of
    the index of an indexed access that has it and does not write it. -/
theorem forall_rematReach' {P : LinstrRM → Prop} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i)
    (hd : ∀ d m, P d → (immMovDst? d.1).isSome → P (renameDst (bodyName m) d))
    (ha : ∀ j x m, P j → idxReg? j.1 = some x → P (withIdxReg (bodyName m) j.1, j.2))
    (hp : ∀ j x, P j → idxReg? j.1 = some x → x ∉ regWrites j.1 → P (idxPin x)) :
    ∀ i ∈ rematReach code, P i := by
  intro i hi
  rcases mem_rematReach' hi with hi | ⟨d, hd', m, h3, rfl⟩ | ⟨j, hj, x, m, h1, rfl⟩ |
    ⟨j, hj, x, h1, h0, rfl⟩
  · exact h i hi
  · exact hd d m (h d hd') h3
  · exact ha j x m (h j hj) h1
  · exact hp j x (h j hj) h1 h0

/-- The code has as many segments as instructions. -/
@[simp] theorem length_rematReachSegs (code : List LinstrRM) :
    (rematReachSegs code).length = code.length :=
  (forall₂_rematReachSegs code).length_eq.symm

/-- The position map of `rematReach` has one entry per output instruction. -/
@[simp] theorem length_rematReachPos (code : List LinstrRM) :
    (rematReachPos code).length = (rematReach code).length :=
  length_segPos _

/-- The positions of `rematReachPos` are positions of the code. -/
theorem lt_of_mem_rematReachPos {code : List LinstrRM} {k : Nat}
    (h : k ∈ rematReachPos code) : k < code.length := by
  simpa using lt_of_mem_segPos h

/-- **The output instruction at `k` of `rematReach` is in the segment of the instruction of
    the code at the position `rematReachPos` gives.** -/
theorem getElem?_rematReach {code : List LinstrRM} {k j : Nat} {i : LinstrRM}
    (hi : (rematReach code)[k]? = some i) (hj : (rematReachPos code)[k]? = some j) :
    ∃ i0 s, code[j]? = some i0 ∧ ReachSeg code i0 s ∧ i ∈ s := by
  obtain ⟨s, hs, his⟩ := getElem?_segPos hi hj
  obtain ⟨i0, h0, hr⟩ := getElem?_of_forall₂ (forall₂_rematReachSegs code) hs
  exact ⟨i0, s, h0, hr, his⟩

/-- The code at most triples in length. -/
theorem length_rematReach_le (code : List LinstrRM) :
    (rematReach code).length ≤ 3 * code.length := by
  rw [rematReach, List.length_flatten, ← length_rematReachSegs code]
  refine sum_length_le _ 3 fun s hs => ?_
  obtain ⟨j, -, hr⟩ := exists_mem_of_forall₂ (forall₂_rematReachSegs code) hs
  rcases hr with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> simp

/-! ## The composite -/

/-- **The allocation input passes**: `carrySplit`, then `localNames keep`, then `rematReach`;
    `keep` lists the names read after the code, which `localNames` does not rename. -/
def allocPrep (keep : List String) (code : List LinstrRM) : List LinstrRM :=
  rematReach (localNames keep (carrySplit code))

/-- The position map of `allocPrep`: the position in the code of each output instruction
    (`localNames` keeps positions). -/
def allocPrepPos (keep : List String) (code : List LinstrRM) : List Nat :=
  (rematReachPos (localNames keep (carrySplit code))).map fun k => (carrySplitPos code).getD k 0

/-- The position map of `allocPrep` has one entry per output instruction. -/
@[simp] theorem length_allocPrepPos (keep : List String) (code : List LinstrRM) :
    (allocPrepPos keep code).length = (allocPrep keep code).length := by
  simp [allocPrepPos, allocPrep]

/-- The positions of `allocPrepPos` are positions of the code. -/
theorem lt_of_mem_allocPrepPos {keep : List String} {code : List LinstrRM} {k : Nat}
    (h : k ∈ allocPrepPos keep code) : k < code.length := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hj' : j < (carrySplitPos code).length := by
    simpa using lt_of_mem_rematReachPos hj
  have hm : (carrySplitPos code).getD j 0 ∈ carrySplitPos code := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    exact List.getElem_mem hj'
  exact lt_of_mem_carrySplitPos hm

/-- **`allocPrep` preserves an instruction-wise property** stable under the rewrites of its
    three passes. -/
theorem forall_allocPrep {P : LinstrRM → Prop} {keep : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i)
    (hc : ∀ x ss t m, P (.Lopn [.reg x] "ADCXHI:64" ss, t) →
      P (.Lopn [.reg (bodyName m)] "ADCXHI:64" ss, t) ∧ P (carryMov x (bodyName m)))
    (hr : ∀ i j, InstrRen i j → P i → P j)
    (hd : ∀ d m, P d → (immMovDst? d.1).isSome → P (renameDst (bodyName m) d))
    (ha : ∀ j x m, P j → idxReg? j.1 = some x → P (withIdxReg (bodyName m) j.1, j.2))
    (hp : ∀ x, P (idxPin x)) : ∀ i ∈ allocPrep keep code, P i :=
  forall_rematReach (forall_localNames (forall_carrySplit 0 h hc) hr) hd ha hp

/-- **`allocPrep` preserves an instruction-wise property** stable under the rewrites of its
    three passes, with the renaming of `localNames` as a `LocalRen` (tied destinations and
    array bases kept), and the liveness instruction of an index related to the access it
    follows, which does not write that index. -/
theorem forall_allocPrep' {P : LinstrRM → Prop} {keep : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i)
    (hc : ∀ x ss t m, P (.Lopn [.reg x] "ADCXHI:64" ss, t) →
      P (.Lopn [.reg (bodyName m)] "ADCXHI:64" ss, t) ∧ P (carryMov x (bodyName m)))
    (hr : ∀ i j, LocalRen i j → P i → P j)
    (hd : ∀ d m, P d → (immMovDst? d.1).isSome → P (renameDst (bodyName m) d))
    (ha : ∀ j x m, P j → idxReg? j.1 = some x → P (withIdxReg (bodyName m) j.1, j.2))
    (hp : ∀ j x, P j → idxReg? j.1 = some x → x ∉ regWrites j.1 → P (idxPin x)) :
    ∀ i ∈ allocPrep keep code, P i :=
  forall_rematReach' (forall_localNames' (forall_carrySplit 0 h hc) hr) hd ha hp

/-- The position map of `allocPrep` as a function: the position in the code of each output
    position, and the end of the code at the end. -/
def prepMap (keep : List String) (A : List LinstrRM) (x : Nat) : Nat :=
  (carrySplitPos A).getD ((rematReachPos (localNames keep (carrySplit A))).getD
    x (localNames keep (carrySplit A)).length) A.length

/-- `prepMap` agrees with `allocPrepPos` on the positions of `allocPrep`. -/
theorem getElem?_allocPrepPos {keep : List String} {A : List LinstrRM} {x : Nat}
    (hx : x < (allocPrep keep A).length) :
    (allocPrepPos keep A)[x]? = some (prepMap keep A x) := by
  set L := localNames keep (carrySplit A)
  have hx' : x < (rematReachPos L).length := by
    rw [← length_allocPrepPos] at hx
    simpa [allocPrepPos] using hx
  have hj : (rematReachPos L).getD x L.length ∈ rematReachPos L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx']
    exact List.getElem_mem hx'
  have hjl : (rematReachPos L).getD x L.length < (carrySplitPos A).length := by
    have := lt_of_mem_rematReachPos hj
    simpa [L, carrySplitPos, carrySplit] using this
  unfold allocPrepPos prepMap
  rw [List.getElem?_map, List.getElem?_eq_getElem hx']
  simp only [Option.map_some, Option.some.injEq]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
  have e : (rematReachPos L).getD x L.length = (rematReachPos L)[x] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx']
  rw [e] at hjl
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', List.getElem?_eq_getElem hjl]

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
