/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LcmdFlags

/-!
# Carry chains in the machine carry flag

The region export threads a carry through a register: `ADCXHI:64 x, [a, s, c]` binds the
carry-out of `ADCX:64 d, [a, s, c]` to `x`, and the next add of the chain reads `x` as its
third source. The printer then sets the flag from the register before each add and stores it
after. The pass `flagChain` rewrites a chain whose first carry-in is the constant zero into
`ADD:64` followed by two-source `ADCX:64`, which reads the flag, and removes the carry-out
bindings between its adds.

The pass runs on the code given to the allocation (`List LinstrRM`), before the allocation
input passes. It has no semantic theorem: the validator of the allocated body checks the
result. A chain that does not qualify is left unchanged. A chain qualifies when

* its adds are on registers and its first carry-in was last written by a move of zero in the
  same block,
* every carry-out but the last is named by its binding and by the next add only (and by the
  carry-out binding of that add), and is not read after the code,
* the instructions between two adds leave the carry flag unchanged: they are flag neutral, or
  a product `MUL` directly followed by its high word `MULXHI`, which the high-product fusion
  turns into one `MULX`,
* no flag set before the chain is read after its first add.

## Main definitions

* `carryAdd?`, `carryOut?`: a three-source carry add on registers, and the binding of its
  carry-out.
* `FlagOps`, `cfOps`: the instructions of a chain in one flag, and those of the carry flag.
* `findLink`: the next add of a chain and the instructions before it.
* `linkTail`, `chainAt?`: the segments of the later adds of a chain, and of a whole chain.
* `flagChainSegs`, `flagChain`: the output with one segment per input instruction, and the
  pass.
* `FlagSeg`: the segment of one instruction.
* `SegOk`: the segments of a part of a code, in which the name of a removed carry-out binding
  is dead.

## Main results

* `FlagSeg.names`: a segment names registers of its instruction only.
* `findLink_eq_some`: the split of the code at the next add of a chain.
* `noName_of_soleUseB`: a carry-out with a sole use is named by its binding, the add that
  reads it and the carry-out binding of that add only.
* `SegOk.append`: the segments of two consecutive parts of a code.
* `segOk_linkTail`, `segOk_chainAt?`, `segOk_flagChainGo`: the segments of the later adds of a
  chain, of a chain and of the pass satisfy `SegOk`.
* `forall₂_flagChainSegs`, `forall_flagChain`, `names_flagChain`: the segments of the output, an
  instruction-wise property of the output, and its names.
* `flagChain_filter_ctl`: the instructions that are not operations are unchanged and in order.
* `not_mem_names_of_dropped`: the name of a removed carry-out binding is dead in the output.
* `flagChain_eq_self`: code without a carry add on registers is unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.LcmdFlags (opnEffect flagsLiveAux)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat (opRegNames)

/-! ## The instructions of a chain -/

/-- The register names an instruction mentions. -/
def instrNames : LinstrR → List String
  | .Lopn ds _ ss => (ds ++ ss).flatMap opRegNames
  | .Lcond c _ | .Ligoto c => opRegNames c
  | .LstoreLabel d _ => [d]
  | .Lcall ra _ => ra.toList
  | _ => []

/-- The operands `(d, a, s, c)` of a carry add `ADCX:64 d, [a, s, c]` on registers. -/
def carryAdd? : LinstrR → Option (String × String × String × String)
  | .Lopn [.reg d] o [.reg a, .reg s, .reg c] =>
      if o = "ADCX:64" then some (d, a, s, c) else none
  | _ => none

/-- The destination `x` of a carry-out binding `ADCXHI:64 x, [a, s, c]` of the carry add with
    the operands `p = (d, a, s, c)`. -/
def carryOut? (p : String × String × String × String) : LinstrR → Option String
  | .Lopn [.reg x] o [.reg a, .reg s, .reg c] =>
      if o = "ADCXHI:64" ∧ (a, s, c) = p.2 then some x else none
  | _ => none

/-- The destination of a move of the constant zero to a register. -/
def zeroMov? : LinstrR → Option String
  | .Lopn [.reg x] o [.imm 0] => if stripWidthTag o = "MOV" then some x else none
  | _ => none

/-- The instructions are a product `MUL` and its high word `MULXHI` on the same sources. The
    high-product fusion makes them one `MULX`, which leaves the flags unchanged. -/
def mulPairB : LinstrR → LinstrR → Bool
  | .Lopn _ o ss, .Lopn _ o' ss' =>
      stripWidthTag o == "MUL" && stripWidthTag o' == "MULXHI" && decide (ss = ss')
  | _, _ => false

/-- The instruction is an operation that leaves the flags unchanged. -/
def neutralB : LinstrR → Bool
  | .Lopn _ o ss => opnEffect o ss == .neutral
  | _ => false

/-- The instructions of a chain in one flag: a first add without carry-in and the later adds,
    which read and write the flag. -/
structure FlagOps where
  /-- The mnemonic of the first add. -/
  head : String
  /-- The mnemonic of a later add. -/
  link : String

/-- A chain in the carry flag. -/
def cfOps : FlagOps := ⟨"ADD:64", "ADCX:64"⟩

/-- The two-address form of `o d, [a, s]` at a commutative `o`, with a copy of `a` into `d`
    when `d` is neither source. -/
def twoAddr (o : String) (t : MemTag) (d a s : String) : List LinstrRM :=
  if a = d then [(.Lopn [.reg d] o [.reg d, .reg s], t)]
  else if s = d then [(.Lopn [.reg d] o [.reg d, .reg a], t)]
  else [(.Lopn [.reg d] "MOV:64" [.reg a], t), (.Lopn [.reg d] o [.reg d, .reg s], t)]

/-! ## The pass -/

/-- The next add of a chain with the carry-out `x`: the operands and the tag of the first carry
    add that reads `x` as its carry-in only, with the instructions before and after it. The
    instructions before it leave the flags unchanged. -/
def findLink (x : String) : List LinstrRM →
    Option (List LinstrRM × ((String × String × String × String) × MemTag) × List LinstrRM)
  | [] => none
  | [i] =>
      match carryAdd? i.1 with
      | some q => if q.2.2.2 = x then some ([], (q, i.2), []) else none
      | none => none
  | i :: j :: rest =>
      match carryAdd? i.1 with
      | some q => if q.2.2.2 = x then some ([], (q, i.2), j :: rest) else none
      | none =>
          if neutralB i.1 then
            (findLink x (j :: rest)).map fun r => (i :: r.1, r.2)
          else if mulPairB i.1 j.1 then
            (findLink x rest).map fun r => (i :: j :: r.1, r.2)
          else none

/-- The number of instructions of a code that name `x`. -/
def mentions (x : String) (l : List LinstrRM) : Nat :=
  l.countP fun i => (instrNames i.1).contains x

/-- Whether the carry-out `x` serves the add with the operands `q` only: `x` is none of the
    other operands of the add and none of the names `keep`, and the instructions of `code` that
    name it are its binding, the add and, when it follows directly in `r`, the carry-out
    binding of the add. -/
def soleUseB (keep : List String) (code : List LinstrRM) (x : String)
    (q : String × String × String × String) (r : List LinstrRM) : Bool :=
  x != q.1 && x != q.2.1 && x != q.2.2.1 && !keep.contains x &&
    mentions x code == 2 + (if (r.head?.bind fun i => carryOut? q i.1).isSome then 1 else 0)

/-- The segments of the later adds of a chain after the add with the operands `p`, and the code
    after the chain; `none` when a carry-out does not qualify. The first argument bounds the
    number of adds. -/
def linkTail (ops : FlagOps) (keep : List String) (code : List LinstrRM) :
    Nat → (String × String × String × String) → List LinstrRM →
      Option (List (List LinstrRM) × List LinstrRM)
  | 0, _, _ => none
  | _ + 1, _, [] => some ([], [])
  | n + 1, p, hi :: rest =>
      match carryOut? p hi.1 with
      | none => some ([], hi :: rest)
      | some x =>
          match findLink x rest with
          | none => none
          | some (sk, (q, t), r) =>
              if soleUseB keep code x q r then
                (linkTail ops keep code n q r).map fun y =>
                  ([] :: (sk.map ([·]) ++ twoAddr ops.link t q.1 q.2.1 q.2.2.1 :: y.1), y.2)
              else none

/-- The segments of a chain of at least two adds that starts at `p`, and the code after it. The
    list `zs` holds the registers that are zero before `p`. -/
def chainAt? (ops : FlagOps) (keep : List String) (code : List LinstrRM) (zs : List String)
    (p : LinstrRM) (rest : List LinstrRM) :
    Option (List (List LinstrRM) × List LinstrRM) :=
  match carryAdd? p.1 with
  | none => none
  | some q =>
      if zs.contains q.2.2.2 && !flagsLiveAux true (rest.map fun i => ⟨0, i.1⟩) then
        match linkTail ops keep code (rest.length + 1) q rest with
        | some (s :: ss, r) => some (twoAddr ops.head p.2 q.1 q.2.1 q.2.2.1 :: s :: ss, r)
        | _ => none
      else none

/-- The registers known to be zero after the instruction `i`, given those before it: an
    operation removes its destinations and a move of zero adds its own, and every other
    instruction leaves none. -/
def zeroStep (zs : List String) (i : LinstrRM) : List String :=
  match i.1 with
  | .Lopn ds _ _ =>
      (zeroMov? i.1).toList ++ zs.filter fun z => !(ds.flatMap opRegNames).contains z
  | _ => []

/-- The segments of the pass on the rest of `code`, with the registers `zs` that are zero
    before it. The first argument bounds the number of steps. -/
def flagChainGo (ops : FlagOps) (keep : List String) (code : List LinstrRM) :
    Nat → List String → List LinstrRM → List (List LinstrRM)
  | 0, _, l => l.map ([·])
  | _ + 1, _, [] => []
  | n + 1, zs, p :: rest =>
      match chainAt? ops keep code zs p rest with
      | some (ss, r) => ss ++ flagChainGo ops keep code n (ss.flatten.foldl zeroStep zs) r
      | none => [p] :: flagChainGo ops keep code n (zeroStep zs p) rest

/-- The output of the pass with one segment per instruction of the code; `keep` lists the
    names read after the code. -/
def flagChainSegs (keep : List String) (code : List LinstrRM) : List (List LinstrRM) :=
  flagChainGo cfOps keep code code.length [] code

/-- **The carry chains of a code in the carry flag**: each qualifying chain becomes an
    `ADD:64` and two-source `ADCX:64` without the carry-out bindings between them. The list
    `keep` holds the names read after the code. -/
def flagChain (keep : List String) (code : List LinstrRM) : List LinstrRM :=
  (flagChainSegs keep code).flatten

/-! ## The segments -/

/-- The segment of the instruction `i` in the output of the pass at the instructions `ops`: `i`
    itself, nothing for a carry-out binding, or the two-address form of a carry add on
    registers at one of the mnemonics of `ops`. -/
def FlagSeg (ops : FlagOps) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [i] ∨ (s = [] ∧ ∃ x ss, i.1 = .Lopn [.reg x] "ADCXHI:64" ss) ∨
    ∃ o d a b c, (o = ops.head ∨ o = ops.link) ∧
      i.1 = .Lopn [.reg d] "ADCX:64" [.reg a, .reg b, .reg c] ∧ s = twoAddr o i.2 d a b

/-- The form of an instruction that `carryAdd?` accepts. -/
theorem carryAdd?_eq_some {w : LinstrR} {q : String × String × String × String}
    (h : carryAdd? w = some q) :
    w = .Lopn [.reg q.1] "ADCX:64" [.reg q.2.1, .reg q.2.2.1, .reg q.2.2.2] := by
  unfold carryAdd? at h
  grind

/-- The form of an instruction that `carryOut?` accepts. -/
theorem carryOut?_eq_some {p : String × String × String × String} {w : LinstrR} {x : String}
    (h : carryOut? p w = some x) :
    w = .Lopn [.reg x] "ADCXHI:64" [.reg p.2.1, .reg p.2.2.1, .reg p.2.2.2] := by
  unfold carryOut? at h
  grind

/-- The two-address form is not empty. -/
theorem twoAddr_ne_nil (o : String) (t : MemTag) (d a s : String) : twoAddr o t d a s ≠ [] := by
  grind [twoAddr]

/-- The instructions of the two-address form name its three registers only. -/
theorem names_twoAddr {o d a s y : String} {t : MemTag} {j : LinstrRM}
    (hj : j ∈ twoAddr o t d a s) (hy : y ∈ instrNames j.1) : y = d ∨ y = a ∨ y = s := by
  unfold twoAddr at hj
  grind [instrNames, opRegNames]

/-- **A segment names registers of its instruction only.** -/
theorem FlagSeg.names {ops : FlagOps} {i j : LinstrRM} {s : List LinstrRM} {y : String}
    (h : FlagSeg ops i s) (hj : j ∈ s) (hy : y ∈ instrNames j.1) : y ∈ instrNames i.1 := by
  rcases h with rfl | ⟨rfl, -⟩ | ⟨o, d, a, b, c, -, hi, rfl⟩
  · grind
  · grind
  · have := names_twoAddr hj hy
    rw [hi]
    grind [instrNames, opRegNames]

/-- The instruction form of the next add of a chain and the split of the code at it. -/
theorem findLink_eq_some {x : String} {l sk r : List LinstrRM}
    {q : String × String × String × String} {t : MemTag}
    (h : findLink x l = some (sk, (q, t), r)) :
    ∃ i : LinstrRM, carryAdd? i.1 = some q ∧ i.2 = t ∧ q.2.2.2 = x ∧ l = sk ++ i :: r := by
  induction l using findLink.induct x generalizing sk with
  | case7 i j rest h1 h2 ih =>
    simp only [findLink, h1, h2, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨⟨sk', y⟩, h', he⟩ := h
    grind
  | case8 i j rest h1 h2 h3 ih =>
    simp only [findLink, h1, h2, h3, ↓reduceIte] at h
    cases hf : findLink x rest with
    | none => rw [hf] at h; cases h
    | some y => rw [hf] at h; grind
  | _ => grind [findLink]

/-- No instruction of the code names `x`. -/
def NoName (x : String) (l : List LinstrRM) : Prop := ∀ j ∈ l, x ∉ instrNames j.1

/-- A name is absent from a concatenation when it is absent from both parts. -/
@[simp, grind =] theorem noName_append {x : String} {l l' : List LinstrRM} :
    NoName x (l ++ l') ↔ NoName x l ∧ NoName x l' := by
  simp [NoName, or_imp, forall_and]

/-- A name is absent from a nonempty code when it is absent from the first instruction and from
    the rest. -/
@[simp, grind =] theorem noName_cons {x : String} {i : LinstrRM} {l : List LinstrRM} :
    NoName x (i :: l) ↔ x ∉ instrNames i.1 ∧ NoName x l := by
  simp [NoName]

/-- The carry-out binding of `x` is an instruction of `m` with an empty segment in `segs`. -/
def Dropped (x : String) (m : List LinstrRM) (segs : List (List LinstrRM)) : Prop :=
  ∃ i ss, (i, ([] : List LinstrRM)) ∈ m.zip segs ∧ i.1 = .Lopn [.reg x] "ADCXHI:64" ss

/-- The segments `segs` of the part `m` of a code `pre ++ m ++ r`: each is a `FlagSeg` of its
    instruction, and the name of a removed carry-out binding is none of `keep` and occurs
    neither in the rest of the code nor in the segments. -/
structure SegOk (ops : FlagOps) (keep : List String) (pre m : List LinstrRM)
    (segs : List (List LinstrRM)) (r : List LinstrRM) : Prop where
  /-- The segments are those of the instructions. -/
  seg : List.Forall₂ (FlagSeg ops) m segs
  /-- The name of a removed binding is dead. -/
  dead : ∀ x, Dropped x m segs →
    x ∉ keep ∧ NoName x pre ∧ NoName x r ∧ NoName x segs.flatten

/-- A name occurs in no instruction exactly when the number of its mentions is zero. -/
theorem mentions_eq_zero {x : String} {l : List LinstrRM} : mentions x l = 0 ↔ NoName x l := by
  simp [mentions, NoName, List.countP_eq_zero]

/-- The mentions of a concatenation add up. -/
theorem mentions_append (x : String) (l l' : List LinstrRM) :
    mentions x (l ++ l') = mentions x l + mentions x l' := by
  simp [mentions]

/-- An instruction that names `x` adds one mention. -/
theorem mentions_cons_of_mem {x : String} {i : LinstrRM} (h : x ∈ instrNames i.1)
    (l : List LinstrRM) : mentions x (i :: l) = mentions x l + 1 := by
  simp [mentions, h]

/-- A name absent from the code is absent from its segments. -/
theorem noName_flatten {ops : FlagOps} {x : String} {m : List LinstrRM}
    {segs : List (List LinstrRM)} (h : List.Forall₂ (FlagSeg ops) m segs) (hx : NoName x m) :
    NoName x segs.flatten := by
  induction h with
  | nil => grind [NoName]
  | cons hs _ ih =>
    have h1 := ih (by grind [NoName])
    grind [NoName, FlagSeg.names]

/-- Unchanged instructions are their own segments. -/
theorem segOk_self (ops : FlagOps) (keep : List String) (pre m r : List LinstrRM) :
    SegOk ops keep pre m (m.map ([·])) r := by
  constructor
  · induction m with
    | nil => simp
    | cons i m ih => exact .cons (Or.inl rfl) ih
  · rintro x ⟨i, ss, hz, -⟩
    have := (List.of_mem_zip hz).2
    simp at this

/-- The segments of two consecutive parts of a code. -/
theorem SegOk.append {ops : FlagOps} {keep : List String} {pre m m' r : List LinstrRM}
    {s s' : List (List LinstrRM)} (h : SegOk ops keep pre m s (m' ++ r))
    (h' : SegOk ops keep (pre ++ m) m' s' r) : SegOk ops keep pre (m ++ m') (s ++ s') r := by
  constructor
  · exact List.rel_append h.seg h'.seg
  · rintro x ⟨i, ss, hz, hi⟩
    rw [List.zip_append h.seg.length_eq] at hz
    rcases List.mem_append.mp hz with hz | hz
    · have h1 := h.dead x ⟨i, ss, hz, hi⟩
      have h2 := noName_flatten (x := x) h'.seg (by grind)
      grind
    · have h1 := h'.dead x ⟨i, ss, hz, hi⟩
      have h2 := noName_flatten (x := x) h.seg (by grind)
      grind

/-- The parts of a chain step of `linkTail` at a carry-out binding of `x`. -/
theorem linkTail_cons_some {ops : FlagOps} {keep : List String} {code : List LinstrRM} {n : Nat}
    {p : String × String × String × String} {hi : LinstrRM} {rest r : List LinstrRM}
    {segs : List (List LinstrRM)} {x : String} (hx : carryOut? p hi.1 = some x)
    (h : linkTail ops keep code (n + 1) p (hi :: rest) = some (segs, r)) :
    ∃ sk q t r1 segs1, findLink x rest = some (sk, (q, t), r1) ∧
      soleUseB keep code x q r1 = true ∧ linkTail ops keep code n q r1 = some (segs1, r) ∧
      segs = [] :: (sk.map ([·]) ++ twoAddr ops.link t q.1 q.2.1 q.2.2.1 :: segs1) := by
  simp only [linkTail, hx] at h
  cases hf : findLink x rest with
  | none => simp [hf] at h
  | some y =>
    obtain ⟨sk, ⟨q, t⟩, r1⟩ := y
    simp only [hf] at h
    split at h
    · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨sk, q, t, r1, y.1, rfl, by assumption, hy, rfl⟩
    · cases h

/-- The instructions that name a carry-out with a sole use are its binding, the add that reads
    it and the carry-out binding of that add. -/
theorem noName_of_soleUseB {keep : List String} {pre sk r : List LinstrRM} {hi i : LinstrRM}
    {q : String × String × String × String} (hq : carryAdd? i.1 = some q)
    (hh : q.2.2.2 ∈ instrNames hi.1)
    (h : soleUseB keep (pre ++ hi :: (sk ++ i :: r)) q.2.2.2 q r = true) :
    (q.2.2.2 ∉ keep ∧ q.2.2.2 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧ q.2.2.2 ≠ q.2.2.1) ∧
      NoName q.2.2.2 pre ∧ NoName q.2.2.2 sk ∧
      (NoName q.2.2.2 r ∨ ((r.head?.bind fun j => carryOut? q j.1).isSome ∧
        NoName q.2.2.2 r.tail)) := by
  have hi2 : q.2.2.2 ∈ instrNames i.1 := by
    rw [carryAdd?_eq_some hq]; simp [instrNames, opRegNames]
  have hr : ∀ j r', r = j :: r' → (carryOut? q j.1).isSome → q.2.2.2 ∈ instrNames j.1 := by
    intro j r' _ ho
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ho
    rw [carryOut?_eq_some hy]
    simp [instrNames, opRegNames]
  simp only [soleUseB, Bool.and_eq_true, beq_iff_eq, mentions_append, mentions_cons_of_mem hh,
    mentions_cons_of_mem hi2] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨by simpa using h4, by simpa using h1, by simpa using h2, by simpa using h3⟩, ?_⟩
  simp only [← mentions_eq_zero]
  rcases r with _ | ⟨j, r'⟩
  · simp only [List.head?_nil, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at h5
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  · cases ho : carryOut? q j.1 with
    | none =>
      simp only [List.head?_cons, Option.bind_some, ho, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at h5
      exact ⟨by omega, by omega, Or.inl (by omega)⟩
    | some y =>
      rw [mentions_cons_of_mem (hr j r' rfl (by simp [ho]))] at h5
      simp only [List.head?_cons, Option.bind_some, ho, Option.isSome_some, ↓reduceIte] at h5
      exact ⟨by omega, by omega, Or.inr ⟨by simp [ho], by rw [List.tail_cons]; omega⟩⟩

/-- **The segments of the later adds of a chain.** When a carry-out binding of the first add
    follows it directly, its segment is empty. -/
theorem segOk_linkTail {ops : FlagOps} {keep : List String} {code : List LinstrRM} {n : Nat}
    {p : String × String × String × String} {pre l r : List LinstrRM}
    {segs : List (List LinstrRM)} (hc : code = pre ++ l)
    (h : linkTail ops keep code n p l = some (segs, r)) :
    ∃ m, l = m ++ r ∧ SegOk ops keep pre m segs r ∧
      ((l.head?.bind fun i => carryOut? p i.1).isSome →
        ∃ hi m' segs', m = hi :: m' ∧ segs = [] :: segs') := by
  induction n generalizing p pre l segs with
  | zero => simp [linkTail] at h
  | succ n ih =>
    rcases l with _ | ⟨hi, rest⟩
    · simp only [linkTail, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, segOk_self ops keep pre [] [], by simp⟩
    · cases hx : carryOut? p hi.1 with
      | none =>
        simp only [linkTail, hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], rfl, segOk_self ops keep pre [] _, by simp [hx]⟩
      | some x =>
        obtain ⟨sk, q, t, r1, segs1, hf, hs, ht, rfl⟩ := linkTail_cons_some hx h
        obtain ⟨i, hi1, rfl, rfl, rfl⟩ := findLink_eq_some hf
        obtain ⟨m1, rfl, hok, hhd⟩ := ih (pre := pre ++ hi :: sk ++ [i]) (by simp [hc]) ht
        have hh := carryOut?_eq_some hx
        obtain ⟨⟨k1, k2, k3, k4⟩, hpre, hsk, hr⟩ := noName_of_soleUseB hi1
          (by rw [hh]; simp [instrNames, opRegNames]) (by rw [← hc]; exact hs)
        have hr' : NoName q.2.2.2 r ∧ NoName q.2.2.2 segs1.flatten := by
          rcases hr with hr | ⟨ho, hr⟩
          · rw [noName_append] at hr
            exact ⟨hr.2, noName_flatten hok.seg hr.1⟩
          · obtain ⟨hj, m', s', rfl, rfl⟩ := hhd ho
            rw [List.cons_append, List.tail_cons, noName_append] at hr
            cases hok.seg with
            | cons _ hseg => exact ⟨hr.2, by simpa using noName_flatten hseg hr.1⟩
        have hout : ∀ y, NoName y sk → NoName y (twoAddr ops.link i.2 q.1 q.2.1 q.2.2.1) →
            NoName y segs1.flatten → NoName y ([] :: (sk.map ([·]) ++
              twoAddr ops.link i.2 q.1 q.2.1 q.2.2.1 :: segs1)).flatten := by
          intro y h1 h2 h3
          have h4 := noName_flatten (segOk_self ops keep pre sk r).seg h1
          simp only [List.flatten_cons, List.flatten_append, List.nil_append, noName_append]
          exact ⟨h4, h2, h3⟩
        refine ⟨hi :: (sk ++ i :: m1), by simp, ⟨?_, ?_⟩, fun _ => ⟨_, _, _, rfl, rfl⟩⟩
        · exact .cons (Or.inr (Or.inl ⟨rfl, _, _, hh⟩)) (List.rel_append
            (segOk_self ops keep pre sk r).seg (.cons (Or.inr (Or.inr ⟨ops.link, q.1, q.2.1,
              q.2.2.1, q.2.2.2, Or.inr rfl, carryAdd?_eq_some hi1, rfl⟩)) hok.seg))
        · rintro y ⟨j, ss, hz, hj⟩
          rw [List.zip_cons_cons, List.mem_cons, List.zip_append (by simp), List.mem_append,
            List.zip_cons_cons, List.mem_cons] at hz
          rcases hz with hz | hz | hz | hz
          · obtain rfl : j = hi := congrArg Prod.fst hz
            obtain rfl : q.2.2.2 = y := by grind
            refine ⟨k1, hpre, hr'.1, hout _ hsk (fun j hj hy => ?_) hr'.2⟩
            have := names_twoAddr hj hy
            grind
          · have := (List.of_mem_zip hz).2
            simp at this
          · exact absurd (congrArg Prod.snd hz).symm (twoAddr_ne_nil _ _ _ _ _)
          · have h1 := hok.dead y ⟨j, ss, hz, hj⟩
            have h2 : y ∉ instrNames i.1 := by grind
            refine ⟨h1.1, by grind, h1.2.2.1, hout _ (by grind) (fun j hj hy => h2 ?_)
              h1.2.2.2⟩
            have := names_twoAddr hj hy
            rw [carryAdd?_eq_some hi1]
            grind [instrNames, opRegNames]

/-- **The segments of a chain** that starts at the instruction `p` of a code. -/
theorem segOk_chainAt? {ops : FlagOps} {keep : List String} {code : List LinstrRM}
    {zs : List String} {p : LinstrRM} {pre rest r : List LinstrRM}
    {ss : List (List LinstrRM)} (hc : code = pre ++ p :: rest)
    (h : chainAt? ops keep code zs p rest = some (ss, r)) :
    ∃ m, p :: rest = m ++ r ∧ SegOk ops keep pre m ss r := by
  obtain ⟨q, s, ss', hq, hl, rfl⟩ : ∃ q s ss', carryAdd? p.1 = some q ∧
      linkTail ops keep code (rest.length + 1) q rest = some (s :: ss', r) ∧
      ss = twoAddr ops.head p.2 q.1 q.2.1 q.2.2.1 :: s :: ss' := by
    unfold chainAt? at h
    grind
  obtain ⟨m, rfl, hok, -⟩ := segOk_linkTail (pre := pre ++ [p]) (by simp [hc]) hl
  have hhead : SegOk ops keep pre [p] [twoAddr ops.head p.2 q.1 q.2.1 q.2.2.1] (m ++ r) := by
    constructor
    · exact .cons (Or.inr (Or.inr ⟨_, _, _, _, _, Or.inl rfl, carryAdd?_eq_some hq, rfl⟩)) .nil
    · rintro x ⟨i, ss, hz, -⟩
      grind [twoAddr_ne_nil]
  exact ⟨p :: m, rfl, hhead.append hok⟩

/-- **The segments of the pass** on the part `l` of a code `pre ++ l`. -/
theorem segOk_flagChainGo {ops : FlagOps} {keep : List String} {code : List LinstrRM} (n : Nat)
    {zs : List String} {pre l : List LinstrRM} (hc : code = pre ++ l) :
    SegOk ops keep pre l (flagChainGo ops keep code n zs l) [] := by
  induction n generalizing zs pre l with
  | zero => exact segOk_self ops keep pre l []
  | succ n ih =>
    rcases l with _ | ⟨p, rest⟩
    · exact segOk_self ops keep pre [] []
    · cases h : chainAt? ops keep code zs p rest with
      | none =>
        simp only [flagChainGo, h]
        exact (segOk_self ops keep pre [p] (rest ++ [])).append (ih (by simp [hc]))
      | some y =>
        obtain ⟨ss, r⟩ := y
        obtain ⟨m, hm, hok⟩ := segOk_chainAt? hc h
        simp only [flagChainGo, h, hm]
        rw [← List.append_nil r] at hok
        exact hok.append (ih (by simp [hc, hm]))

/-! ## The pass on a code -/

/-- Each instruction of a code has a segment in the output of the pass. -/
theorem forall₂_flagChainSegs (keep : List String) (code : List LinstrRM) :
    List.Forall₂ (FlagSeg cfOps) code (flagChainSegs keep code) :=
  (segOk_flagChainGo (pre := []) code.length rfl).seg

/-- An instruction of the output is in the segment of an instruction of the code. -/
theorem mem_flagChain {keep : List String} {code : List LinstrRM} {j : LinstrRM}
    (hj : j ∈ flagChain keep code) : ∃ i ∈ code, ∃ s, FlagSeg cfOps i s ∧ j ∈ s := by
  obtain ⟨s, hs, hjs⟩ := List.mem_flatten.mp hj
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hs
  have h := forall₂_flagChainSegs keep code
  exact ⟨_, List.getElem_mem (h.length_eq ▸ hn), _, List.forall₂_iff_get.mp h |>.2 n _ hn, hjs⟩

/-- **A property of the instructions of the output**: it holds when it holds on the code and on
    the two-address forms of each carry add. -/
theorem forall_flagChain {P : LinstrRM → Prop} {keep : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i)
    (h2 : ∀ i ∈ code, ∀ o d a s c, (o = "ADD:64" ∨ o = "ADCX:64") →
      i.1 = .Lopn [.reg d] "ADCX:64" [.reg a, .reg s, .reg c] → ∀ j ∈ twoAddr o i.2 d a s, P j) :
    ∀ j ∈ flagChain keep code, P j := by
  intro j hj
  obtain ⟨i, hi, s, hs, hjs⟩ := mem_flagChain hj
  rcases hs with rfl | ⟨rfl, -⟩ | ⟨o, d, a, b, c, ho, he, rfl⟩
  · grind
  · grind
  · grind [cfOps]

/-- **The output names registers of the code only.** -/
theorem names_flagChain {keep : List String} {code : List LinstrRM} {j : LinstrRM} {y : String}
    (hj : j ∈ flagChain keep code) (hy : y ∈ instrNames j.1) :
    ∃ i ∈ code, y ∈ instrNames i.1 := by
  obtain ⟨i, hi, s, hs, hjs⟩ := mem_flagChain hj
  grind [FlagSeg.names]

/-- The instruction is an operation. -/
def isOpB : LinstrR → Bool
  | .Lopn .. => true
  | _ => false

/-- The instructions of a code that are not operations are those of its segments. -/
theorem filter_flatten_ctl {ops : FlagOps} {m : List LinstrRM} {segs : List (List LinstrRM)}
    (h : List.Forall₂ (FlagSeg ops) m segs) :
    segs.flatten.filter (fun i => !isOpB i.1) = m.filter fun i => !isOpB i.1 := by
  induction h with
  | nil => rfl
  | @cons i s m segs hs _ ih =>
    rw [List.flatten_cons, List.filter_append, ih]
    rcases hs with rfl | ⟨rfl, x, ss, he⟩ | ⟨o, d, a, b, c, -, he, rfl⟩
    · grind
    · grind [isOpB]
    · grind [isOpB, twoAddr]

/-- **The instructions that are not operations** (labels, jumps, calls) are unchanged and in
    order. -/
theorem flagChain_filter_ctl (keep : List String) (code : List LinstrRM) :
    (flagChain keep code).filter (fun i => !isOpB i.1) = code.filter fun i => !isOpB i.1 :=
  filter_flatten_ctl (forall₂_flagChainSegs keep code)

/-- **The name of a removed carry-out binding** is not read after the code and occurs in no
    instruction of the output. -/
theorem not_mem_names_of_dropped {keep : List String} {code : List LinstrRM} {x : String}
    (h : Dropped x code (flagChainSegs keep code)) : x ∉ keep ∧ NoName x (flagChain keep code) := by
  obtain ⟨h1, -, -, h2⟩ := (segOk_flagChainGo (pre := []) code.length rfl).dead x h
  exact ⟨h1, h2⟩

/-- Code without a carry add on registers has unchanged segments. -/
theorem flagChainGo_eq_self {ops : FlagOps} {keep : List String} {code : List LinstrRM} (n : Nat)
    {zs : List String} {l : List LinstrRM} (h : ∀ i ∈ l, carryAdd? i.1 = none) :
    flagChainGo ops keep code n zs l = l.map ([·]) := by
  induction n generalizing zs l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons p rest =>
      have h1 : chainAt? ops keep code zs p rest = none := by grind [chainAt?]
      grind [flagChainGo]

/-- **The pass leaves code without a carry add on registers unchanged.** -/
theorem flagChain_eq_self {keep : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, carryAdd? i.1 = none) : flagChain keep code = code := by
  rw [flagChain, flagChainSegs, flagChainGo_eq_self _ h, ← List.flatMap_def,
    List.flatMap_singleton']

end CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
