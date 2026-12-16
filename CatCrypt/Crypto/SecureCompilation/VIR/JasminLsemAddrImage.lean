/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun

@[expose] public section

set_option autoImplicit false

/-!
# The name-keyed image of a physical body

A printed physical body reaches a word array through a pointer: the pointer of the array is
kept in a frame slot, reloaded into a register, and the indexed access `(%b, %idx, 8)` reads
or writes the memory word at `b + 8 · idx`. The address machine `JasminLsemAddrRun.runA`
runs such a body. The name-keyed machine `lsemFuelMemF` keys its arrays by name; on the
physical body it would read the array named by the base register, a name that stands for a
different array at each reload.

The image of a physical body is the body with every indexed access rewritten to the
name-keyed access of the array whose pointer its base register holds, at the length of that
array. The array of an access is read off the last reload `MOVQ b, q` (or `MOV:64 b, q`) of
the base register `b` from the frame slot `q` in front of it (`reloadOf`), past moves into
names other than `b` and the array slots and past instructions writing neither `b` nor an
array slot, following copies between general-purpose names back to their reload, with
`slotArr q` the array whose pointer `q` holds. The pointer load `LEA:64 b, q` of a
frame-array name `q` that is the slot of an array (`faLoad?`) is a reload of `q` into `b`,
and its image is the cast of the reload of a base. Every other instruction is kept, at the
tag of the address machine (`tagAt`: the one-bit tag for a carry constant, the register tag
otherwise; a 64-bit immediate move of `0` or `1` whose next use reads one bit, `bitStore?`, is
the one-bit move), with the widening multiply read at its width (`normA`). The image has the
length and the program counters of the body without its final return.

## The class

`physImgB slotArr body` is decided on the body: every indexed access at scale `8` follows a
reload of its base register from the slot of an array, and every write to the slot of an
array is a save `MOVQ qsave.R, R` of the register `R` that the slot name names, preceded only
by moves (`slotMov?`) none of which writes `R`, so `R` still holds its entry value.

## Main results

* `slotOfReg`, `reloadOf`, `accArr`, `imgInstr`, `virtImg`: the array of an access and the
  image.
* `bitStore?`, `bitStoreUseB`, `condInNext`, `copyBitNext`, `bitStore?_of_cond`,
  `bitStore?_of_copy`, `imgInstr_bitStore`: the stored bit constant, a 64-bit immediate move
  of `0` or `1` whose next use reads one bit, and its image, the one-bit move.
* `faLoad?`, `reloadOf_succ_faLoad`, `accArr_faLoad`, `imgInstr_faLoad`: the pointer load of
  a frame array as a reload, and its image.
* `keepsB`, `idxKeepB`, `lastDefBelow`, `cidxStart`, `idxKeepRunB`: the load of the index
  register of an indexed store through a cell, found as the last earlier instruction that
  writes the register, and the instructions between it and the address computation.
* `cellIdxStore?`, `cellIdxStore?_spec`, `imgInstr_cellIdxStore`: the indexed store through
  a cell `mem.D.0` whose base `D` is the address `LEA:64 D, (B, X, 8)` of a word of an array,
  and its image, the name-keyed store at the frame slot from which `X` was reloaded.
* `arrImmImg`, `imgInstr_zeroArr`, `imgInstr_storeImm`: the image of an array zeroing
  `ZEROARR` and of a constant-index store `STOREIMM` through the pointer of an array.
* `isSaveB`, `entryRegB`, `slotWriteB`, `accOkB`, `physImgB`: the class.
-/

namespace CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter (untagCaret
  untagCaret_of_caret_free)

/-! ## 1. The image -/

/-- The frame slot `qsave.R` of the register `R`. -/
def slotOfReg (R : String) : String := "qsave." ++ R

/-- A general-purpose name of a printed body other than the stack register: the names of
    `X86Backend.DecodePrinted.gpOk`. A copy between two such names carries a pointer from
    register to register. -/
def gpNameB (r : String) : Bool :=
  ["RAX", "RCX", "RDX", "RBX", "RBP", "RSI", "RDI", "R8", "R9", "R10", "R11", "R12", "R13",
    "R14", "R15"].contains r

/-- The destination operand `x` names `b` or the slot of an array. -/
def dstHitB (slotArr : String → Option (String × Nat)) (b : String) (x : LOperand) : Bool :=
  match x with
  | .reg q => q == b || (slotArr q).isSome
  | .arrIdx q i _ => q == b || i == b || (slotArr q).isSome || (slotArr i).isSome
  | _ => false

/-- The pointer load of a frame array: the address load `LEA:64 d, q` of a frame-array name
    `q` (`faB`) that is the slot of an array in `slotArr`, as `(d, q)`. -/
def faLoad? (slotArr : String → Option (String × Nat)) : LinstrR → Option (String × String)
  | .Lopn [.reg d] o [.reg q] =>
      if o = "LEA:64" ∧ faB q = true ∧ (slotArr q).isSome = true then some (d, q) else none
  | _ => none

/-- The instructions that `faLoad?` reads are the address loads of the frame-array names that
    are array slots. -/
theorem faLoad?_eq_some {slotArr : String → Option (String × Nat)} {i : LinstrR}
    {d q : String} :
    faLoad? slotArr i = some (d, q) ↔
      i = .Lopn [.reg d] "LEA:64" [.reg q] ∧ faB q = true ∧ (slotArr q).isSome = true := by
  unfold faLoad?
  grind

/-- At a slot map without frame-array slots no instruction is a pointer load of a frame
    array. -/
theorem faLoad?_of_slots_not_fa {slotArr : String → Option (String × Nat)}
    (h : ∀ q A n, slotArr q = some (A, n) → faB q = false) (i : LinstrR) :
    faLoad? slotArr i = none := by
  cases hl : faLoad? slotArr i with
  | none => rfl
  | some p => grind [faLoad?_eq_some, Option.isSome_iff_exists]

/-- The pointer load of a frame array is its own normal form on the address machine. -/
theorem normA_faLoad {slotArr : String → Option (String × Nat)} {i : LinstrR} {d q : String}
    (h : faLoad? slotArr i = some (d, q)) : normA i = i := by
  obtain ⟨rfl, -⟩ := faLoad?_eq_some.1 h
  rw [normA_of_caret_free (by decide)]
  simp

/-- The pointer load of a frame array is no move between names. -/
theorem slotMov?_faLoad {slotArr : String → Option (String × Nat)} {i : LinstrR} {d q : String}
    (h : faLoad? slotArr i = some (d, q)) : slotMov? i = none := by
  obtain ⟨rfl, -⟩ := faLoad?_eq_some.1 h
  simp [slotMov?]

/-- A move between names is no pointer load of a frame array. -/
theorem faLoad?_of_slotMov {slotArr : String → Option (String × Nat)} {i : LinstrR}
    {p : String × String} (h : slotMov? i = some p) : faLoad? slotArr i = none := by
  cases hl : faLoad? slotArr i with
  | none => rfl
  | some p' => grind [slotMov?_faLoad]

/-- The frame-array name whose address the instruction loads into `b` (`faLoad?`). -/
def faLoadInto? (slotArr : String → Option (String × Nat)) (b : String) (i : LinstrR) :
    Option String :=
  (faLoad? slotArr i).bind fun p => if p.1 = b then some p.2 else none

/-- An instruction that is no pointer load of a frame array loads none into a name. -/
theorem faLoadInto?_of_none {slotArr : String → Option (String × Nat)} {b : String}
    {i : LinstrR} (h : faLoad? slotArr i = none) : faLoadInto? slotArr b i = none := by
  simp [faLoadInto?, h]

/-- An instruction loads `q` into `b` exactly if it is the pointer load of `q` into `b`. -/
theorem faLoadInto?_eq_some {slotArr : String → Option (String × Nat)} {b q : String}
    {i : LinstrR} : faLoadInto? slotArr b i = some q ↔ faLoad? slotArr i = some (b, q) := by
  unfold faLoadInto?
  grind [Option.bind_eq_some_iff]

/-- The load of a frame array into a name reads the slot map only through which names are
    slots. -/
theorem faLoadInto?_congr {slotArr slotArr' : String → Option (String × Nat)}
    (h : ∀ q, (slotArr q).isSome = (slotArr' q).isSome) (b : String) (i : LinstrR) :
    faLoadInto? slotArr b i = faLoadInto? slotArr' b i := by
  unfold faLoadInto? faLoad?
  simp only [h]

/-- The frame name whose value the register `b` holds before instruction `k` of `body`,
    scanning back from instruction `k - 1`: past a move (`slotMov?`) into a name other than
    `b` and the array slots, and past any other `Lopn` none of whose destinations is `b` or
    an array slot; at a move of `q` into `b`, the slot `q`, or, for a general-purpose `q`
    that is not an array slot, the frame slot whose word `q` holds before that move; at the
    pointer load of a frame array `q` into `b` (`faLoad?`), the frame-array name `q`. The
    result is `none` when the scan meets another `Lopn` writing `b` or an array slot, a move
    into an array slot, an instruction other than an `Lopn`, or the start of the body. -/
def reloadOf (slotArr : String → Option (String × Nat)) (body : Lcmd) : Nat → String →
    Option String
  | 0, _ => none
  | k + 1, b =>
      match body[k]? with
      | some j =>
          match slotMov? j.li_i with
          | some (d, q) =>
              if d = b then
                (if (slotArr q).isNone && gpNameB q then reloadOf slotArr body k q else some q)
              else if (slotArr d).isNone then reloadOf slotArr body k b else none
          | none =>
              match j.li_i with
              | .Lopn ds _ _ =>
                  if ds.any (dstHitB slotArr b) then faLoadInto? slotArr b j.li_i
                  else reloadOf slotArr body k b
              | _ => none
      | none => none

theorem reloadOf_zero (slotArr : String → Option (String × Nat)) (body : Lcmd) (b : String) :
    reloadOf slotArr body 0 b = none := rfl

theorem reloadOf_succ_some {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {j : Linstr} {d q : String} (hb : body[k]? = some j) (hm : slotMov? j.li_i = some (d, q))
    (b : String) :
    reloadOf slotArr body (k + 1) b =
      if d = b then
        (if (slotArr q).isNone && gpNameB q then reloadOf slotArr body k q else some q)
      else if (slotArr d).isNone then reloadOf slotArr body k b else none := by
  simp [reloadOf, hb, hm]

theorem reloadOf_succ_lopn {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {j : Linstr} (hb : body[k]? = some j) (hm : slotMov? j.li_i = none)
    {ds : List LOperand} {o : String} {ss : List LOperand} (hx : j.li_i = .Lopn ds o ss)
    (b : String) :
    reloadOf slotArr body (k + 1) b =
      if ds.any (dstHitB slotArr b) then faLoadInto? slotArr b j.li_i
      else reloadOf slotArr body k b := by
  rw [hx] at hm
  simp only [reloadOf, hb, hx, hm]

theorem reloadOf_succ_other {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {j : Linstr} (hb : body[k]? = some j) (hm : slotMov? j.li_i = none)
    (hx : ∀ ds o ss, j.li_i ≠ .Lopn ds o ss) (b : String) :
    reloadOf slotArr body (k + 1) b = none := by
  cases hj : j.li_i with
  | Lopn ds o ss => exact absurd hj (hx ds o ss)
  | _ => rw [hj] at hm; simp only [reloadOf, hb, hj, hm]

/-- **The pointer load of a frame array is the reload of its name**: after `LEA:64 d, q` the
    scan of `d` is `q`. -/
theorem reloadOf_succ_faLoad {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {j : Linstr} {d q : String} (hb : body[k]? = some j)
    (hl : faLoad? slotArr j.li_i = some (d, q)) :
    reloadOf slotArr body (k + 1) d = some q := by
  rw [reloadOf_succ_lopn hb (slotMov?_faLoad hl) (faLoad?_eq_some.1 hl).1]
  simp [dstHitB, faLoadInto?, hl]

/-- The scan of `reloadOf` past a non-move `Lopn` that loads no frame array into `b`, writing
    neither `b` nor an array slot. -/
theorem reloadOf_succ_none_eq {slotArr : String → Option (String × Nat)} {body : Lcmd}
    {k : Nat} {j : Linstr} (hb : body[k]? = some j) (hm : slotMov? j.li_i = none) (b : String)
    {q : String} (h : reloadOf slotArr body (k + 1) b = some q)
    (hl : faLoadInto? slotArr b j.li_i = none := by
      first
        | assumption
        | exact faLoadInto?_of_none (by assumption)
        | simp [faLoadInto?, faLoad?, *]) :
    ∃ ds o ss, j.li_i = .Lopn ds o ss ∧ ds.any (dstHitB slotArr b) = false
      ∧ reloadOf slotArr body k b = some q := by
  cases hx : j.li_i with
  | Lopn ds o ss =>
      rw [reloadOf_succ_lopn hb hm hx, hl] at h
      split_ifs at h with hd
      exact ⟨ds, o, ss, rfl, Bool.eq_false_iff.mpr hd, h⟩
  | _ => rw [reloadOf_succ_other hb hm (by intro ds o ss he; rw [hx] at he; cases he)] at h; cases h

/-- The instruction that `reloadOf` finds: a move of `q` into a name, or the pointer load of
    the frame array `q` (`faLoad?`), before instruction `k`. -/
theorem reloadOf_spec {slotArr : String → Option (String × Nat)} {body : Lcmd} :
    ∀ {k : Nat} {b q : String}, reloadOf slotArr body k b = some q →
      ∃ j i b', j < k ∧ body[j]? = some i
        ∧ (slotMov? i.li_i = some (b', q) ∨ faLoad? slotArr i.li_i = some (b', q))
  | 0, _, _, h => by cases h
  | k + 1, b, q, h => by
      cases hb : body[k]? with
      | none => simp [reloadOf, hb] at h
      | some i =>
          cases hm : slotMov? i.li_i with
          | none =>
              cases hl : faLoadInto? slotArr b i.li_i with
              | none =>
                  obtain ⟨-, -, -, -, -, h'⟩ := reloadOf_succ_none_eq hb hm b h
                  obtain ⟨j, i', b', hj, hi', hm'⟩ := reloadOf_spec h'
                  exact ⟨j, i', b', Nat.lt_succ_of_lt hj, hi', hm'⟩
              | some q' =>
                  have hlea := faLoadInto?_eq_some.1 hl
                  rw [reloadOf_succ_faLoad hb hlea] at h
                  cases h
                  exact ⟨k, i, b, Nat.lt_succ_self k, hb, Or.inr hlea⟩
          | some p =>
              obtain ⟨d, q'⟩ := p
              rw [reloadOf_succ_some hb hm] at h
              split_ifs at h with h1 h2 h3
              · obtain ⟨j, i', b', hj, hi', hm'⟩ := reloadOf_spec h
                exact ⟨j, i', b', Nat.lt_succ_of_lt hj, hi', hm'⟩
              · cases h
                exact ⟨k, i, d, Nat.lt_succ_self k, hb, Or.inl hm⟩
              · obtain ⟨j, i', b', hj, hi', hm'⟩ := reloadOf_spec h
                exact ⟨j, i', b', Nat.lt_succ_of_lt hj, hi', hm'⟩

/-- The scan `reloadOf` over a body held as an array, indexed in constant time. -/
def reloadOfA (slotArr : String → Option (String × Nat)) (body : Array Linstr) : Nat → String →
    Option String
  | 0, _ => none
  | k + 1, b =>
      match body[k]? with
      | some j =>
          match slotMov? j.li_i with
          | some (d, q) =>
              if d = b then
                (if (slotArr q).isNone && gpNameB q then reloadOfA slotArr body k q else some q)
              else if (slotArr d).isNone then reloadOfA slotArr body k b else none
          | none =>
              match j.li_i with
              | .Lopn ds _ _ =>
                  if ds.any (dstHitB slotArr b) then faLoadInto? slotArr b j.li_i
                  else reloadOfA slotArr body k b
              | _ => none
      | none => none

/-- The array scan at the array of a body is the list scan. -/
theorem reloadOfA_toArray (slotArr : String → Option (String × Nat)) (body : Lcmd) :
    ∀ (k : Nat) (b : String), reloadOfA slotArr body.toArray k b = reloadOf slotArr body k b
  | 0, _ => rfl
  | k + 1, b => by
      simp only [reloadOfA, reloadOf, List.getElem?_toArray, reloadOfA_toArray slotArr body k]

/-- `reloadOf` evaluated on the array of the body. -/
def reloadOfImpl (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (b : String) : Option String :=
  reloadOfA slotArr body.toArray k b

/-- The scan `reloadOf` is evaluated as `reloadOfImpl`. -/
@[csimp] theorem reloadOf_eq_impl : @reloadOf = @reloadOfImpl := by
  funext slotArr body k b
  exact (reloadOfA_toArray slotArr body k b).symm

/-- The array, with its length, whose pointer the register `b` holds at instruction `k` of
    `body`: the array of the name `q` from which `b` was last reloaded (`reloadOf`). -/
def accArr (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) (b : String) :
    Option (String × Nat) :=
  (reloadOf slotArr body k b).bind slotArr

/-- `accArr` over a body held as an array. -/
def accArrA (slotArr : String → Option (String × Nat)) (body : Array Linstr) (k : Nat)
    (b : String) : Option (String × Nat) :=
  (reloadOfA slotArr body k b).bind slotArr

/-- `accArrA` at the array of a body is `accArr`. -/
theorem accArrA_toArray (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (b : String) : accArrA slotArr body.toArray k b = accArr slotArr body k b := by
  simp only [accArrA, accArr, reloadOfA_toArray]

/-- **After the pointer load of a frame array the register holds the pointer of its array.** -/
theorem accArr_faLoad {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {j : Linstr} {d q : String} (hb : body[k]? = some j)
    (hl : faLoad? slotArr j.li_i = some (d, q)) :
    accArr slotArr body (k + 1) d = slotArr q := by
  simp [accArr, reloadOf_succ_faLoad hb hl]

/-- The instruction is a 64-bit copy `MOV:64 R, d` of `d` into a name `R ≠ d` such that the
    first instruction of `js` that names `R` reads it only as a one-bit value (`bitUseB`). -/
def bitCopyB (d : String) (js : List Linstr) : LinstrR → Bool
  | .Lopn [.reg R] o [.reg s] =>
      o == "MOV:64" && s == d && R != d && (useFirst bitUseB R js || useFirst valUseB R js)
  | _ => false

/-- The first instruction of a list that names `d` is a copy of `d` whose destination is next
    read only as a one-bit value (`bitCopyB`, with the rest of the list after the copy). -/
def copyBitFirst (d : String) : List Linstr → Bool
  | [] => false
  | j :: js => bitCopyB d js j.li_i || (!namesB d j.li_i && copyBitFirst d js)

/-- The first instruction after position `k` of `body` that names `d` is a copy `MOV:64 R, d`
    whose destination `R` is next read only as a one-bit value. -/
def copyBitNext (body : Lcmd) (k : Nat) (d : String) : Bool :=
  copyBitFirst d (body.drop (k + 1))

/-- The first instruction after position `k` of `body` that names `d` reads it only as the
    condition of a select (`condUseB`). -/
def condInNext (body : Lcmd) (k : Nat) (d : String) : Bool :=
  useFirst condUseB d (body.drop (k + 1))

/-- The first instruction after position `k` of `body` that names `d` reads it only as a value of
    a select on the second reload scratch (`valUseB`). -/
def valInNext (body : Lcmd) (k : Nat) (d : String) : Bool :=
  useFirst valUseB d (body.drop (k + 1))

/-- The instruction writes the name `o` among its destinations. -/
def writesB (o : String) : LinstrR → Bool
  | .Lopn ds _ _ => ds.any (opNamesB o)
  | _ => false

/-- The name `o` is last written, among the instructions of `rev` (the earlier instructions of
    the body, last first), by one that is not 64-bit-tagged: the value of a one-bit operation,
    whose mnemonic is untagged or carries a narrower width tag (`MOV` from `MOV^1`), as against
    a 64-bit word (`MOV:64`, `ADD:64`, ...). Reads of `o` in between are skipped, and the
    write may lie in an earlier block of the body. -/
def bitWriterB (rev : List Linstr) (o : String) : Bool :=
  match rev.find? (fun j => writesB o j.li_i) with
  | some j =>
      match j.li_i with
      | .Lopn [.reg o'] opn _ => o' == o && !opn.endsWith ":64"
      | _ => false
  | none => false

/-- The select `CMOV:64 x, [c, a, b]` reads `d` as one value; its other value is a one-bit
    word written by `bitWriterB` over `rev`. A select of two 64-bit words over a constant slot
    has a 64-bit writer for the other value and is not a one-bit select. -/
def otherBitB (rev : List Linstr) (d : String) : LinstrR → Bool
  | .Lopn [.reg _] _ [.reg _, .reg a, .reg b] =>
      if a == d then bitWriterB rev b else bitWriterB rev a
  | _ => false

/-- The first instruction of a list that names `d` reads it only as a value of a select whose
    other value is a one-bit word (`slotValUseB`, `otherBitB`); `rev` holds the earlier
    instructions, last first. -/
def slotValFirst (rev : List Linstr) (d : String) : List Linstr → Bool
  | [] => false
  | j :: js =>
      (slotValUseB d j.li_i && otherBitB rev d j.li_i)
        || (!namesB d j.li_i && slotValFirst (j :: rev) d js)

/-- The first instruction after position `k` of `body` that names `d` reads it only as a value
    of a select whose other value is a one-bit word (`slotValFirst`). -/
def slotValInNext (body : Lcmd) (k : Nat) (d : String) : Bool :=
  slotValFirst (body.take (k + 1)).reverse d (body.drop (k + 1))

/-- The next use of the destination `d` of a move at position `k` of `body` reads only one bit
    of it: for a general-purpose name, the condition of a select (`condInNext`) or a value of a
    select on the second reload scratch (`valInNext`); for any other name, a carry-in
    (`carryInNext`), a copy whose destination is next read only as a one-bit value, as a
    carry-in, a condition or a scratch select value (`copyBitNext`), or a value of a select
    (`slotValInNext`). -/
def bitStoreUseB (body : Lcmd) (k : Nat) (d : String) : Bool :=
  if gpNameB d then condInNext body k d || valInNext body k d
  else carryInNext body k d || copyBitNext body k d || slotValInNext body k d

/-- The instruction at position `k` of `body` is a stored bit constant: a 64-bit immediate
    move `MOV:64 d, #n` with `n < 2` into a name `d` that is no cell name, whose next use reads
    only one bit of `d` (`bitStoreUseB`); as `(d, n)`. The machine writes the word `n`, whose
    low bit, the bit a carry-in reads of a frame word (`JasminLsemAddrMem.bitA`) and the bit
    the condition of a select reads, is `n`. -/
def bitStore? (body : Lcmd) (k : Nat) : LinstrR → Option (String × Nat)
  | .Lopn [.reg d] o [.imm n] =>
      if o = "MOV:64" ∧ n < 2 ∧ hasPrefix d "mem." = false ∧ bitStoreUseB body k d = true
      then some (d, n)
      else none
  | _ => none

/-- The instruction at position `k` of `body` is a stored bit constant (`bitStore?`). -/
def bitStoreB (body : Lcmd) (k : Nat) (i : LinstrR) : Bool := (bitStore? body k i).isSome

/-- A stored bit constant is the move `MOV:64 d, #n` of `0` or `1` into a name that is no cell
    name: a general-purpose name next read as the condition of a select, or another name next
    read as a carry-in or copied into a name next read only as a one-bit value. -/
theorem bitStore?_spec {body : Lcmd} {k : Nat} {i : LinstrR} {d : String} {n : Nat}
    (h : bitStore? body k i = some (d, n)) :
    i = .Lopn [.reg d] "MOV:64" [.imm n] ∧ n < 2 ∧ hasPrefix d "mem." = false
      ∧ (gpNameB d = true ∧ (condInNext body k d = true ∨ valInNext body k d = true)
        ∨ gpNameB d = false ∧ (carryInNext body k d = true ∨ copyBitNext body k d = true
          ∨ slotValInNext body k d = true)) := by
  unfold bitStore? at h
  split at h
  · split_ifs at h with hc
    cases h
    obtain ⟨rfl, h1, h2, h3⟩ := hc
    refine ⟨rfl, h1, h2, ?_⟩
    unfold bitStoreUseB at h3
    cases hg : gpNameB d <;> simp_all [or_assoc]
  · cases h

/-- `useFirst u d` holds after position `k` when the instruction at `k + 1` has the use
    `u d`. -/
theorem useFirst_of_next (u : String → LinstrR → Bool) {body : Lcmd} {k : Nat} {d : String}
    {l : Linstr} (hl : body[k + 1]? = some l) (hu : u d l.li_i = true) :
    useFirst u d (body.drop (k + 1)) = true := by
  have hlt : k + 1 < body.length := (List.getElem?_eq_some_iff.mp hl).1
  have e : body[k + 1] = l := (List.getElem?_eq_some_iff.mp hl).2
  simp [List.drop_eq_getElem_cons hlt, e, useFirst, hu]

/-- A 64-bit immediate move of `0` or `1` into a general-purpose name that is no cell name,
    followed by a select reading the name only as its condition, is a stored bit constant. -/
theorem bitStore?_of_cond {body : Lcmd} {k : Nat} {d : String} {n : Nat} {l : Linstr}
    (hn : n < 2) (hd : hasPrefix d "mem." = false) (hg : gpNameB d = true)
    (hl : body[k + 1]? = some l) (hc : condUseB d l.li_i = true) :
    bitStore? body k (.Lopn [.reg d] "MOV:64" [.imm n]) = some (d, n) := by
  simp [bitStore?, hn, hd, bitStoreUseB, hg, condInNext, useFirst_of_next condUseB hl hc]

/-- A copy `MOV:64 R, d` at `k + 1` into `R ≠ d`, with `R` next read only as a one-bit value,
    gives `copyBitNext` at `k`. -/
theorem copyBitNext_of_next {body : Lcmd} {k : Nat} {d R : String} {l : Linstr}
    (hl : body[k + 1]? = some l) (hli : l.li_i = .Lopn [.reg R] "MOV:64" [.reg d])
    (hR : R ≠ d) (hu : useFirst bitUseB R (body.drop (k + 2)) = true) :
    copyBitNext body k d = true := by
  have hlt : k + 1 < body.length := (List.getElem?_eq_some_iff.mp hl).1
  have e : body[k + 1] = l := (List.getElem?_eq_some_iff.mp hl).2
  simp [copyBitNext, List.drop_eq_getElem_cons hlt, e, copyBitFirst, bitCopyB, hli, hR, hu]

/-- A copy `MOV:64 R, d` at `k + 1` into `R ≠ d`, with `R` next read only as a value of a select
    on the second reload scratch, gives `copyBitNext` at `k`. -/
theorem copyBitNext_of_next_val {body : Lcmd} {k : Nat} {d R : String} {l : Linstr}
    (hl : body[k + 1]? = some l) (hli : l.li_i = .Lopn [.reg R] "MOV:64" [.reg d])
    (hR : R ≠ d) (hu : useFirst valUseB R (body.drop (k + 2)) = true) :
    copyBitNext body k d = true := by
  have hlt : k + 1 < body.length := (List.getElem?_eq_some_iff.mp hl).1
  have e : body[k + 1] = l := (List.getElem?_eq_some_iff.mp hl).2
  simp [copyBitNext, List.drop_eq_getElem_cons hlt, e, copyBitFirst, bitCopyB, hli, hR, hu]

/-- A 64-bit immediate move of `0` or `1` into a general-purpose name that is no cell name,
    followed by a select reading the name only as a value (`valUseB`), is a stored bit constant. -/
theorem bitStore?_of_val {body : Lcmd} {k : Nat} {d : String} {n : Nat} {l : Linstr}
    (hn : n < 2) (hd : hasPrefix d "mem." = false) (hg : gpNameB d = true)
    (hl : body[k + 1]? = some l) (hc : valUseB d l.li_i = true) :
    bitStore? body k (.Lopn [.reg d] "MOV:64" [.imm n]) = some (d, n) := by
  simp [bitStore?, hn, hd, bitStoreUseB, hg, valInNext, useFirst_of_next valUseB hl hc]

/-- A 64-bit immediate move of `0` or `1` into a name that is neither a cell name nor a
    general-purpose name, followed by its copy `MOV:64 R, d` into `R ≠ d` and then an
    instruction reading `R` only as a select value on the second reload scratch, is a stored bit
    constant. -/
theorem bitStore?_of_copy_val {body : Lcmd} {k : Nat} {d R : String} {n : Nat} {l l2 : Linstr}
    (hn : n < 2) (hd : hasPrefix d "mem." = false) (hg : gpNameB d = false)
    (hl : body[k + 1]? = some l) (hli : l.li_i = .Lopn [.reg R] "MOV:64" [.reg d])
    (hR : R ≠ d) (hl2 : body[k + 2]? = some l2) (hu : valUseB R l2.li_i = true) :
    bitStore? body k (.Lopn [.reg d] "MOV:64" [.imm n]) = some (d, n) := by
  simp [bitStore?, hn, hd, bitStoreUseB, hg,
    copyBitNext_of_next_val hl hli hR (useFirst_of_next valUseB hl2 hu)]

/-- A 64-bit immediate move of `0` or `1` into a name that is neither a cell name nor a
    general-purpose name, followed by its copy `MOV:64 R, d` into `R ≠ d` and then an
    instruction reading `R` only as a one-bit value, is a stored bit constant. -/
theorem bitStore?_of_copy {body : Lcmd} {k : Nat} {d R : String} {n : Nat} {l l2 : Linstr}
    (hn : n < 2) (hd : hasPrefix d "mem." = false) (hg : gpNameB d = false)
    (hl : body[k + 1]? = some l) (hli : l.li_i = .Lopn [.reg R] "MOV:64" [.reg d])
    (hR : R ≠ d) (hl2 : body[k + 2]? = some l2) (hu : bitUseB R l2.li_i = true) :
    bitStore? body k (.Lopn [.reg d] "MOV:64" [.imm n]) = some (d, n) := by
  simp [bitStore?, hn, hd, bitStoreUseB, hg,
    copyBitNext_of_next hl hli hR (useFirst_of_next bitUseB hl2 hu)]

/-- An instruction other than a 64-bit immediate move is no stored bit constant. -/
theorem bitStore?_of_ne {body : Lcmd} {k : Nat} {i : LinstrR}
    (h : ∀ d n, i ≠ .Lopn [.reg d] "MOV:64" [.imm n]) : bitStore? body k i = none := by
  cases hb : bitStore? body k i with
  | none => rfl
  | some p => exact absurd (bitStore?_spec hb).1 (h p.1 p.2)

theorem bitStoreB_eq_false {body : Lcmd} {k : Nat} {i : LinstrR}
    (h : bitStore? body k i = none) : bitStoreB body k i = false := by
  simp [bitStoreB, h]

theorem bitStore?_of_bitStoreB {body : Lcmd} {k : Nat} {i : LinstrR}
    (h : bitStoreB body k i = false) : bitStore? body k i = none := by
  simpa [bitStoreB] using h

/-- The load of an operand of an indexed store through a cell: a move between names
    (`slotMov?`) or a 64-bit immediate move, as its destination and its source name or
    literal. -/
def cellOpMov? (i : LinstrR) : Option (String × (String ⊕ Nat)) :=
  match slotMov? i with
  | some (d, s) => some (d, .inl s)
  | none =>
      match i with
      | .Lopn [.reg d] o [.imm n] => if o = "MOV:64" then some (d, .inr n) else none
      | _ => none

/-- The index of an indexed store through a cell, with the address register `D` and the
    destination `d1` of the load of the value: a frame slot `q` that is neither a
    general-purpose name nor an array slot and is neither `D` nor `d1`, or a literal. -/
def cellIdxOkB (slotArr : String → Option (String × Nat)) (D d1 : String) :
    String ⊕ Nat → Bool
  | .inl q => d1 != q && D != q && !gpNameB q && (slotArr q).isNone
  | .inr _ => true

/-- The image of an indexed store through a cell of `v` into the array `A` of length `n`: at
    a frame slot `q` the name-keyed store `STOREIDX A[q] := v`, and at a literal `j` the
    constant-index store `STOREIMM A, [A, v, #j]`. -/
def cellStoreImg (A : String) (n : Nat) (idx : String ⊕ Nat) (v : String) : LinstrRM :=
  match idx with
  | .inl q => (.Lopn [.reg A] "STOREIDX" [.arrIdx A q 8, .reg v], .store 64 n)
  | .inr j => (.Lopn [.reg A] "STOREIMM" [.reg A, .reg v, .imm j], .storeImm 64 n)

/-- The instruction is an `Lopn` none of whose destination operands names `r`: its step
    writes no word of `r`. -/
def keepsB (r : String) : LinstrR → Bool
  | .Lopn ds _ _ => !ds.any (opNamesB r)
  | _ => false

/-- The instruction keeps the index register `X` and a frame-slot index `q` (`keepsB`). -/
def idxKeepB (X : String) (idx : String ⊕ Nat) (i : LinstrR) : Bool :=
  keepsB X i && (match idx with
    | .inl q => keepsB q i
    | .inr _ => true)

/-- The last position below `n` whose instruction does not keep `X` (`keepsB`): the last
    instruction before `n` that writes `X`, or a label, branch, call or return before `n`. -/
def lastDefBelow (X : String) (body : Lcmd) : Nat → Option Nat
  | 0 => none
  | n + 1 => if (body[n]?).all (fun i => keepsB X i.li_i) then lastDefBelow X body n else some n

/-- The position of the load of the index register of the window of an indexed store through a
    cell at position `k`: the last position below `k - 2` whose instruction does not keep the
    index register `X` of the address computation at `k - 2` (`lastDefBelow`); `0` without
    such an address computation or such a position. -/
def cidxStart (body : Lcmd) (k : Nat) : Nat :=
  match body[k - 2]? with
  | some ⟨_, .Lopn _ _ [.arrIdx _ X _]⟩ => (lastDefBelow X body (k - 2)).getD 0
  | _ => 0

/-- Every instruction at the positions `a`, ..., `b - 1` of `body` keeps the index register `X`
    and the index `idx` (`idxKeepB`). -/
def idxKeepRunB (X : String) (idx : String ⊕ Nat) (body : Lcmd) (a b : Nat) : Bool :=
  (List.range (b - a)).all fun t => (body[a + t]?).any fun i => idxKeepB X idx i.li_i

/-- The instruction at position `k` of `body` is an indexed store through a cell: the store
    `MOV:64 mem.D.0, v` of a register `v` other than `D`, whose base `D` is written two
    instructions before by `LEA:64 D, (B, X, 8)` with `B` the pointer of the array `A` of
    length `n` (`accArr` at the address), whose instruction in between is the load of the value
    (`cellOpMov?`) into a name other than `D`, and whose index register `X` is loaded at
    `cidxStart body k`, the last earlier instruction that writes `X`, from a frame slot or a
    literal `idx` (`cellOpMov?`, `cellIdxOkB`) by a move that is no stored bit constant
    (`bitStore?`), with every instruction between the load and the address computation an
    `Lopn` that writes neither `X` nor a frame-slot index (`idxKeepRunB`); as `(A, n, idx, v)`.
    The store writes `v` at the word `8 · idx` of `A`. -/
def cellIdxStore? (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) :
    LinstrR → Option (String × Nat × (String ⊕ Nat) × String)
  | .Lopn [.reg c] o [.reg v] =>
      match cellParts? c, body[k - 2]?, body[cidxStart body k]?, body[k - 1]? with
      | some (D, off), some l, some r, some m =>
          match l.li_i, cellOpMov? r.li_i, cellOpMov? m.li_i with
          | .Lopn [.reg D'] o' [.arrIdx B X 8], some (X', q), some (d1, _) =>
              if o = "MOV:64" ∧ 3 ≤ k ∧ off = 0 ∧ v ≠ D ∧ o' = "LEA:64" ∧ D' = D ∧ X' = X
                  ∧ d1 ≠ D ∧ cellIdxOkB slotArr D d1 q = true ∧ cidxStart body k + 3 ≤ k
                  ∧ bitStore? body (cidxStart body k) r.li_i = none
                  ∧ idxKeepRunB X q body (cidxStart body k + 1) (k - 2) = true then
                (accArr slotArr body (k - 2) B).map fun p => (p.1, p.2, q, v)
              else none
          | _, _, _ => none
      | _, _, _, _ => none
  | _ => none

/-- Off the shape `MOV:64 c, v` between names the instruction is no indexed store through a
    cell. -/
theorem cellIdxStore?_of_ne (slotArr : String → Option (String × Nat)) {body : Lcmd}
    {k : Nat} {i : LinstrR} (h : ∀ c v, i ≠ .Lopn [.reg c] "MOV:64" [.reg v]) :
    cellIdxStore? slotArr body k i = none := by
  unfold cellIdxStore?
  split
  · rename_i c o v
    split
    · split
      · split_ifs with hc
        · exact absurd (by rw [hc.1]) (h c v)
        · rfl
      · rfl
    · rfl
  · rfl

/-- **The indexed store through a cell** (`cellIdxStore?`): the store `MOV:64 c, v` with `c`
    the cell `mem.D.0`, the address `LEA:64 D, (B, X, 8)` at `k - 2` with `B` the pointer of
    `A`, the load of `X` from `q` at `cidxStart body k`, at most `k - 3`, which is no stored
    bit constant, the load of the value into `d1` at `k - 1`, and between the load of `X` and
    the address computation only instructions that keep `X` and `q` (`idxKeepB`). -/
theorem cellIdxStore?_spec {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {i : LinstrR} {A v : String} {q : String ⊕ Nat} {n : Nat}
    (h : cellIdxStore? slotArr body k i = some (A, n, q, v)) :
    ∃ c D B X d1 s l r m, i = .Lopn [.reg c] "MOV:64" [.reg v] ∧ cellParts? c = some (D, 0)
      ∧ 3 ≤ k ∧ v ≠ D
      ∧ body[k - 2]? = some l ∧ l.li_i = .Lopn [.reg D] "LEA:64" [.arrIdx B X 8]
      ∧ body[cidxStart body k]? = some r ∧ cellOpMov? r.li_i = some (X, q)
      ∧ body[k - 1]? = some m ∧ cellOpMov? m.li_i = some (d1, s)
      ∧ d1 ≠ D ∧ cellIdxOkB slotArr D d1 q = true
      ∧ accArr slotArr body (k - 2) B = some (A, n)
      ∧ cidxStart body k + 3 ≤ k ∧ bitStore? body (cidxStart body k) r.li_i = none
      ∧ ∀ p, cidxStart body k < p → p < k - 2 →
          ∃ x, body[p]? = some x ∧ idxKeepB X q x.li_i = true := by
  unfold cellIdxStore? at h
  split at h
  · rename_i c o v'
    split at h
    · rename_i D off l r m hc hl hr hm
      split at h
      · rename_i D' o' B X X' q' d1 s hli hr' hm'
        split_ifs at h with hcond
        obtain ⟨rfl, h3, rfl, hv, rfl, rfl, rfl, hd1, hok, hj3, hbs, hrun⟩ := hcond
        obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        refine ⟨c, _, B, _, d1, s, l, r, m, rfl, hc, h3, hv, hl, hli, hr, hr', hm, hm', hd1, hok,
          hp, hj3, hbs, fun p hp1 hp2 => ?_⟩
        simp only [idxKeepRunB, List.all_eq_true, List.mem_range] at hrun
        have := hrun (p - (cidxStart body k + 1)) (by omega)
        rw [show cidxStart body k + 1 + (p - (cidxStart body k + 1)) = p by omega] at this
        cases hx : body[p]? with
        | none => rw [hx] at this; cases this
        | some x => rw [hx] at this; exact ⟨x, rfl, by simpa using this⟩
      · cases h
    · cases h
  · cases h

/-- The image of an array zeroing or a constant-index store through a register `b` that holds
    the pointer of the array `A` of length `n` (`accArr`): the zeroing
    `ZEROARR [], [b, #n', #w']` is the name-keyed zeroing of `A` at the tag `.zero 64 n`, and
    the store `STOREIMM d, [b, v, #k]` is the name-keyed store `STOREIMM A, [A, v, #k]` at the
    tag `.storeImm 64 n`; `none` for every other instruction and for a base register without
    an array. The mnemonic is read through `untagCaret`, as `tagA` reads it. -/
def arrImmImg (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) :
    LinstrR → Option LinstrRM
  | .Lopn [] o [.reg b, .imm n', .imm w'] =>
      if untagCaret o = "ZEROARR" then
        match accArr slotArr body k b with
        | some (A, n) => some (.Lopn [.reg A] "ZEROARR" [.imm n', .imm w'], .zero 64 n)
        | none => none
      else none
  | .Lopn [.reg _] o [.reg b, .reg v, .imm j] =>
      if untagCaret o = "STOREIMM" then
        match accArr slotArr body k b with
        | some (A, n) => some (.Lopn [.reg A] "STOREIMM" [.reg A, .reg v, .imm j], .storeImm 64 n)
        | none => none
      else none
  | _ => none

/-- An instruction whose `untagCaret` is neither `ZEROARR` nor `STOREIMM` has no image by
    `arrImmImg`. -/
theorem arrImmImg_of_ne (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    {ds : List LOperand} {o : String} {ss : List LOperand} (h1 : untagCaret o ≠ "ZEROARR")
    (h2 : untagCaret o ≠ "STOREIMM") : arrImmImg slotArr body k (.Lopn ds o ss) = none := by
  grind only [= arrImmImg.eq_def]

/-- `arrImmImg_of_ne` at a mnemonic without `^`. -/
theorem arrImmImg_of_ne_of_caret_free (slotArr : String → Option (String × Nat)) (body : Lcmd)
    (k : Nat) {ds : List LOperand} {o : String} {ss : List LOperand} (h1 : o ≠ "ZEROARR")
    (h2 : o ≠ "STOREIMM") (hc : '^' ∉ o.toList := by decide) :
    arrImmImg slotArr body k (.Lopn ds o ss) = none :=
  arrImmImg_of_ne slotArr body k (by rwa [untagCaret_of_caret_free hc])
    (by rwa [untagCaret_of_caret_free hc])

/-- `arrImmImg` reads the body only through the array scan of the base register of the
    instruction. -/
theorem arrImmImg_isSome_mono {slotArr : String → Option (String × Nat)} {b1 b2 : Lcmd}
    {k1 k2 : Nat} {i : LinstrR}
    (hmono : ∀ x, (∃ ds o ss, i = .Lopn ds o (.reg x :: ss)) →
      (accArr slotArr b1 k1 x).isSome = true → (accArr slotArr b2 k2 x).isSome = true)
    (h : (arrImmImg slotArr b1 k1 i).isSome = true) :
    (arrImmImg slotArr b2 k2 i).isSome = true := by
  grind only [= arrImmImg.eq_def, = Option.isSome_some, = Option.isSome_none]

/-- An image by `arrImmImg` is an `Lopn`. -/
theorem arrImmImg_lopn {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {i : LinstrR} {r : LinstrRM} (h : arrImmImg slotArr body k i = some r) :
    ∃ ds o ss, r.1 = .Lopn ds o ss := by
  grind only [= arrImmImg.eq_def]

/-- The instruction is an address computation `LEA:64 D, (b, X, 8)` based at `b`. -/
def leaBaseUseB (b : String) : LinstrR → Bool
  | .Lopn [.reg _] o [.arrIdx B _ 8] => o == "LEA:64" && B == b
  | _ => false

/-- The instruction is an indexed load `LOADIDX d, (b, x, 8)` or store
    `STOREIDX d, (b, x, 8), v` based at `b` that names `b` nowhere else. -/
def idxBaseUseB (b : String) : LinstrR → Bool
  | .Lopn [.reg d] o [.arrIdx B x 8] =>
      untagCaret o == "LOADIDX" && B == b && d != b && x != b
  | .Lopn [.reg d] o [.arrIdx B x 8, .reg v] =>
      untagCaret o == "STOREIDX" && B == b && d != b && x != b && v != b
  | _ => false

/-- Among the instructions of `is`, the first that names `b` other than an indexed access based
    at `b` (`idxBaseUseB`) is an address computation based at `b` (`leaBaseUseB`). -/
def leaFirst (b : String) : List Linstr → Bool
  | [] => false
  | j :: js => leaBaseUseB b j.li_i || ((idxBaseUseB b j.li_i || !namesB b j.li_i) && leaFirst b js)

/-- **The reload of the base of an address computation**: the instruction at position `k` of
    `body` is a move `MOVQ b, q` or `MOV:64 b, q` from a name `q` that holds an array pointer
    (`slotArr q` is defined), and an address computation `LEA:64 D, (b, X, 8)` reads it: the
    instruction at `k + 2`, or the first instruction after `k` that names `b` other than an
    indexed access based at `b` (`leaFirst`); as `(b, q)`. Such a move is the source of the
    width guard on `q` that the address computation reads. The image reads an indexed access
    through `b` as an access of the array of `q`, which reads no word of `b`; the passes after
    the allocation may place such accesses and other instructions between the reload and the
    address computation. The pointer load `LEA:64 b, q` of a frame array (`faLoad?`) is a
    reload of a base at every position, as `(b, q)`: the name `q` holds the address in the
    image. -/
def baseReload? (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) :
    LinstrR → Option (String × String)
  | .Lopn [.reg b] o [.reg q] =>
      if (o = "MOVQ" ∨ o = "MOV:64") ∧ (slotArr q).isSome = true ∧
          ((body[k + 2]?).any (fun l => leaBaseUseB b l.li_i)
            || leaFirst b (body.drop (k + 1))) = true
      then some (b, q) else faLoad? slotArr (.Lopn [.reg b] o [.reg q])
  | _ => none

/-- The pointer load of a frame array is a reload of a base at every position. -/
theorem baseReload?_faLoad {slotArr : String → Option (String × Nat)} {i : LinstrR}
    {d q : String} (h : faLoad? slotArr i = some (d, q)) (body : Lcmd) (k : Nat) :
    baseReload? slotArr body k i = some (d, q) := by
  obtain ⟨rfl, -⟩ := faLoad?_eq_some.1 h
  simp [baseReload?, h]

/-- Off the shape of a move between names the instruction is no reload of a base. -/
theorem baseReload?_of_ne (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    {i : LinstrR} (h : ∀ b o q, i ≠ .Lopn [.reg b] o [.reg q]) :
    baseReload? slotArr body k i = none := by
  grind only [= baseReload?.eq_def]

/-- A reload of a base is a move from a name that holds an array pointer or the address load
    of such a frame-array name. -/
theorem baseReload?_spec {slotArr : String → Option (String × Nat)} {body : Lcmd} {k : Nat}
    {i : LinstrR} {b q : String} (h : baseReload? slotArr body k i = some (b, q)) :
    (i = .Lopn [.reg b] "MOVQ" [.reg q] ∨ i = .Lopn [.reg b] "MOV:64" [.reg q]
        ∨ i = .Lopn [.reg b] "LEA:64" [.reg q] ∧ faB q = true)
      ∧ (slotArr q).isSome = true := by
  unfold baseReload? at h
  grind [faLoad?_eq_some]

/-- A move from a name that holds no array pointer is no reload of a base. -/
theorem baseReload?_of_slot_none (slotArr : String → Option (String × Nat)) (body : Lcmd)
    (k : Nat) {b o q : String} (h : slotArr q = none) :
    baseReload? slotArr body k (.Lopn [.reg b] o [.reg q]) = none := by
  cases hr : baseReload? slotArr body k (.Lopn [.reg b] o [.reg q]) with
  | none => rfl
  | some p =>
      obtain ⟨b', q'⟩ := p
      have ⟨h1, h2⟩ := baseReload?_spec hr
      grind

/-- The image of instruction `k` of `body`: an indexed load or store at scale `8` through a
    register that holds the pointer of the array `A` of length `n` is the name-keyed load or
    store on `A` at the shape `(64, n)`; a stored bit constant `MOV:64 d, #n` (`bitStore?`)
    is the untagged move `MOV d, #n` at the one-bit tag `.reg (some 1)`, the write of the bit
    `n`; an indexed store through a cell (`cellIdxStore?`) of `v` at the index `q` of the
    array `A` of length `n` is `cellStoreImg`, the name-keyed store at the shape `(64, n)`
    at a frame slot and the constant-index store at a literal; an array zeroing or a
    constant-index store through the pointer of an array is its image by `arrImmImg`; the
    reload of the base of an address computation and the pointer load of a frame array
    (`baseReload?`) are the cast
    `CASTW_64_64 b, q` at the tag `.reg (some 64)`, which reads the word of `q` as a word of
    width `64`, so the address computation has no width guard on a name that only the image
    holds; every other instruction is `normA` of it at the tag
    `tagAt` of its position. The mnemonic of an indexed access is read through `untagCaret`. -/
def imgInstr (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (i : LinstrR) : LinstrRM :=
  match i with
  | .Lopn [.reg d] o [.arrIdx b idx 8] =>
      if untagCaret o = "LOADIDX" then
        match accArr slotArr body k b with
        | some (A, n) => (.Lopn [.reg d] "LOADIDX" [.arrIdx A idx 8], .load 64 n)
        | none => (normA i, .reg none)
      else (normA i, .reg none)
  | .Lopn [.reg _] o [.arrIdx b idx 8, .reg v] =>
      if untagCaret o = "STOREIDX" then
        match accArr slotArr body k b with
        | some (A, n) => (.Lopn [.reg A] "STOREIDX" [.arrIdx A idx 8, .reg v], .store 64 n)
        | none => (normA i, .reg none)
      else (normA i, .reg none)
  | _ =>
      match bitStore? body k i with
      | some (d, n) => (.Lopn [.reg d] "MOV" [.imm n], .reg (some 1))
      | none =>
          match cellIdxStore? slotArr body k i with
          | some (A, n, q, v) => cellStoreImg A n q v
          | none =>
              match arrImmImg slotArr body k i with
              | some r => r
              | none =>
                  match baseReload? slotArr body k i with
                  | some (b, q) => (.Lopn [.reg b] "CASTW_64_64" [.reg q], .reg (some 64))
                  | none => (normA i, tagAt body k i)

/-- The image of a reload of the base of an address computation is the cast of the word. -/
theorem imgInstr_baseReload (slotArr : String → Option (String × Nat)) {body : Lcmd} {k : Nat}
    {i : LinstrR} {b q : String} (h : baseReload? slotArr body k i = some (b, q))
    (h1 : bitStore? body k i = none) (h2 : cellIdxStore? slotArr body k i = none)
    (h3 : arrImmImg slotArr body k i = none) :
    imgInstr slotArr body k i = (.Lopn [.reg b] "CASTW_64_64" [.reg q], .reg (some 64)) := by
  obtain ⟨hi, -⟩ := baseReload?_spec h
  rcases hi with rfl | rfl | ⟨rfl, -⟩ <;> simp only [imgInstr, h1, h2, h3, h]

/-- **The image of the pointer load of a frame array** `LEA:64 d, q` is the cast
    `CASTW_64_64 d, q` of the name `q`, which holds the address in the image. -/
theorem imgInstr_faLoad {slotArr : String → Option (String × Nat)} {i : LinstrR} {d q : String}
    (h : faLoad? slotArr i = some (d, q)) (body : Lcmd) (k : Nat) :
    imgInstr slotArr body k i = (.Lopn [.reg d] "CASTW_64_64" [.reg q], .reg (some 64)) := by
  have hx := (faLoad?_eq_some.1 h).1
  refine imgInstr_baseReload slotArr (baseReload?_faLoad h body k) ?_ ?_ ?_
  · exact bitStore?_of_ne (by simp [hx])
  · exact cellIdxStore?_of_ne slotArr (by simp [hx])
  · rw [hx]
    exact arrImmImg_of_ne_of_caret_free slotArr body k (by decide) (by decide)

/-- The image of a stored bit constant `MOV:64 d, #n` is the one-bit move `MOV d, #n`. -/
theorem imgInstr_bitStore (slotArr : String → Option (String × Nat)) {body : Lcmd} {k : Nat}
    {i : LinstrR} {d : String} {n : Nat} (h : bitStore? body k i = some (d, n)) :
    imgInstr slotArr body k i = (.Lopn [.reg d] "MOV" [.imm n], .reg (some 1)) := by
  obtain ⟨rfl, -⟩ := bitStore?_spec h
  simp only [imgInstr, h]

/-- The image of an indexed store through a cell (`cellIdxStore?`) of `v` at the index `q` of
    the array `A` of length `n` is `cellStoreImg`. -/
theorem imgInstr_cellIdxStore (slotArr : String → Option (String × Nat)) {body : Lcmd}
    {k : Nat} {i : LinstrR} {A v : String} {q : String ⊕ Nat} {n : Nat}
    (h : cellIdxStore? slotArr body k i = some (A, n, q, v)) :
    imgInstr slotArr body k i = cellStoreImg A n q v := by
  obtain ⟨c, -, -, -, -, -, -, -, -, rfl, -⟩ := cellIdxStore?_spec h
  have hb : bitStore? body k (.Lopn [.reg c] "MOV:64" [.reg v]) = none :=
    bitStore?_of_ne (by simp)
  simp only [imgInstr, hb, h]

/-- The image of the array zeroing `ZEROARR [], [b, #n', #w']` through a register `b` that
    holds the pointer of the array `A` of length `n` is the zeroing of `A` at `.zero 64 n`. -/
theorem imgInstr_zeroArr (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    {b A : String} {n' w' n : Nat} (h : accArr slotArr body k b = some (A, n)) :
    imgInstr slotArr body k (.Lopn [] "ZEROARR" [.reg b, .imm n', .imm w'])
      = (.Lopn [.reg A] "ZEROARR" [.imm n', .imm w'], .zero 64 n) := by
  simp [imgInstr, bitStore?, cellIdxStore?, arrImmImg, h, width_tag]

/-- The image of the constant-index store `STOREIMM d, [b, v, #j]` through a register `b` that
    holds the pointer of the array `A` of length `n` is the store `STOREIMM A, [A, v, #j]` at
    `.storeImm 64 n`. -/
theorem imgInstr_storeImm (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    {d b v A : String} {j n : Nat} (h : accArr slotArr body k b = some (A, n)) :
    imgInstr slotArr body k (.Lopn [.reg d] "STOREIMM" [.reg b, .reg v, .imm j])
      = (.Lopn [.reg A] "STOREIMM" [.reg A, .reg v, .imm j], .storeImm 64 n) := by
  simp [imgInstr, bitStore?, cellIdxStore?, arrImmImg, h, width_tag]

/-- **The image of a physical body**: `imgInstr` at each instruction of the body without its
    final instruction (the return of a printed body). -/
def virtImg (slotArr : String → Option (String × Nat)) (body : Lcmd) : List LinstrRM :=
  body.dropLast.mapIdx fun k i => imgInstr slotArr body k i.li_i

theorem virtImg_length (slotArr : String → Option (String × Nat)) (body : Lcmd) :
    (virtImg slotArr body).length = body.length - 1 := by
  simp [virtImg]

theorem virtImg_getElem? (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat) :
    (virtImg slotArr body)[k]? = (body.dropLast[k]?).map fun i => imgInstr slotArr body k i.li_i
    := by
  simp [virtImg, List.getElem?_mapIdx]

/-! ## 2. The class -/

/-- The instruction is the save `MOVQ qsave.R, R` of a register into its slot. -/
def isSaveB (i : LinstrR) : Bool :=
  match slotMov? i with
  | some (q, R) => q == slotOfReg R
  | none => false

/-- The register `R` holds its entry value at instruction `k`: every instruction before `k`
    is a move (`slotMov?`) whose destination is not `R`. -/
def entryRegB (body : Lcmd) (k : Nat) (R : String) : Bool :=
  (body.take k).all fun j =>
    match slotMov? j.li_i with
    | some (d, _) => d != R
    | none => false

/-- The instruction writes the slot of an array only as a save of a register at its entry
    value: an `Lopn` with a destination naming an array slot is a save `MOVQ qsave.R, R` with
    `entryRegB` at its position. -/
def slotWriteB (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (i : LinstrR) : Bool :=
  match i with
  | .Lopn ds _ _ =>
      ds.all fun
        | .reg q => (slotArr q).isNone ||
            (match slotMov? i with
              | some (q', R) => q' == slotOfReg R && entryRegB body k R
              | none => false)
        | .arr q _ => (slotArr q).isNone
        | .arrIdx q _ _ => (slotArr q).isNone
        | .imm _ => true
  | _ => true

/-- An indexed access of the body resolves to an array: an `LOADIDX` or `STOREIDX` is at
    scale `8` and its base register holds the pointer of an array (`accArr`), and a `ZEROARR`
    or `STOREIMM` has an image by `arrImmImg` (its form, with a base register that holds the
    pointer of an array). The mnemonic is read through `untagCaret`. -/
def accOkB (slotArr : String → Option (String × Nat)) (body : Lcmd) (k : Nat)
    (i : LinstrR) : Bool :=
  match i with
  | .Lopn _ o srcs =>
      if untagCaret o = "LOADIDX" then
        match i with
        | .Lopn [.reg _] _ [.arrIdx b _ 8] => (accArr slotArr body k b).isSome
        | _ => false
      else if untagCaret o = "STOREIDX" then
        match srcs with
        | [.arrIdx b _ 8, .reg _] =>
            (match i with | .Lopn [.reg _] _ _ => true | _ => false)
              && (accArr slotArr body k b).isSome
        | _ => false
      else if untagCaret o = "ZEROARR" ∨ untagCaret o = "STOREIMM" then
        (arrImmImg slotArr body k i).isSome
      else true
  | _ => true

/-- **The class of the image**: every indexed access resolves to an array (`accOkB`) and
    every write to an array slot is a save of a register at its entry value (`slotWriteB`). -/
def physImgB (slotArr : String → Option (String × Nat)) (body : Lcmd) : Bool :=
  (List.range body.length).all fun k =>
    match body[k]? with
    | some i => accOkB slotArr body k i.li_i && slotWriteB slotArr body k i.li_i
    | none => true

end CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
