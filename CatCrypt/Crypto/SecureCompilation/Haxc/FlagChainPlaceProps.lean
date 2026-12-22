/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgCmp

/-!
# Facts about the carry chains in the code given to the allocation

The output `placeChain keep code` of the carry-chain pass keeps the instruction-wise side
conditions of the allocation and of the printed image, the touches and the exposure of the
names that the local renaming keeps, and the reads and writes that a certificate of definite
assignment needs.

## Main results

* `shapeB_placeChain`, `namesQ_placeChain`, `noCArr_placeChain`, `accP_placeChain`,
  `noArrImm_placeChain`, `storeOwnBase_placeChain`, `flagForm_placeChain`,
  `idxAcc_placeChain`: the instruction-wise conditions.
* `cmpRefines_placeChain`: the output refines the code for `cmpAccFreeB`.
* `expoP_placeChain`, `localOkK_placeChain`: the exposed names of the code are exposed in the
  output, and the local renaming keeps them.
* `touches_allocPrep_placeChain`: a kept name an instruction of the code touches is touched by
  an instruction that comes from it.
* `noName_placeChain_of_dropped`: the name of a removed carry-out binding that is not kept
  occurs nowhere in the output.
* `forall₂_placeSegsN`, `PlaceSeg.use`, `PlaceSeg.def_last`: the reads and the writes of a
  segment, for the certificate of definite assignment.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSideCmp
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeak (NoCArr)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (opNames)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInit (Cert)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom (ShapeB shapeB_lopn MnemB NamesQ)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapPins (TouchW)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgArg
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgFlag (FlagForm flagForm_lopn)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgSide (IdxAcc)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgCmp (toL isMemB_mn isCmpB_mn
  cmpRefines_flatten_of_forall₂)

variable {keep : List String} {code : List LinstrRM}

/-! ## 1. The instruction-wise conditions -/

/-- **The output has the shape `ShapeB`** when the code has it. -/
theorem shapeB_placeChain (h : ∀ i ∈ code, ShapeB i.1) :
    ∀ i ∈ placeChain keep code, ShapeB i.1 := by
  refine forall_placeChain (P := fun i => ShapeB i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  have hm : MnemB o' := by rcases ho' with rfl | rfl | rfl | rfl <;> (unfold MnemB; decide)
  exact hj ▸ shapeB_lopn hm

/-- **Every register name of the output satisfies `Q`** when every one of the code does. -/
theorem namesQ_placeChain {Q : String → Prop} (h : ∀ i ∈ code, NamesQ Q i.1) :
    ∀ i ∈ placeChain keep code, NamesQ Q i.1 := by
  refine forall_placeChain (P := fun i => NamesQ Q i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  grind [NamesQ, RegionAllocMapDom.mem_instrNames_lopn]

/-- **The output has no constant-index array operand** when the code has none. -/
theorem noCArr_placeChain (h : ∀ i ∈ code, NoCArr i.1) :
    ∀ i ∈ placeChain keep code, NoCArr i.1 := by
  refine forall_placeChain (P := fun i => NoCArr i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  grind [NoCArr]

/-- **The output has the access form `AccP P`** when the code has it. -/
theorem accP_placeChain {P : String → Prop} (h : ∀ i ∈ code, AccP P i.1) :
    ∀ i ∈ placeChain keep code, AccP P i.1 := by
  refine forall_placeChain (P := fun i => AccP P i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  have hu : X86Backend.PhysImgEmit.AccUntagged o' := by
    rcases ho' with rfl | rfl | rfl | rfl <;> exact accUntagged_of_caret_free (by decide)
  have hb := (hP ds o ss hi).2.2.1
  have hn : o' ≠ "LOADIDX" ∧ o' ≠ "STOREIDX" ∧ o' ≠ "ZEROARR" ∧ o' ≠ "STOREIMM" := by
    rcases ho' with rfl | rfl | rfl | rfl <;> decide
  unfold AccP
  grind

/-- **The output has no constant-index array write** when the code has none. -/
theorem noArrImm_placeChain (h : ∀ i ∈ code, NoArrImm i.1) :
    ∀ i ∈ placeChain keep code, NoArrImm i.1 := by
  refine forall_placeChain (P := fun i => NoArrImm i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  exact hj ▸ noArrImm_lopn (by rcases ho' with rfl | rfl | rfl | rfl <;> decide)

/-- **The memory stores of the output write their own base** when those of the code do. -/
theorem storeOwnBase_placeChain (h : ∀ i ∈ code, StoreOwnBase i.1) :
    ∀ i ∈ placeChain keep code, StoreOwnBase i.1 := by
  refine forall_placeChain (P := fun i => StoreOwnBase i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  have hm : isMemStore o' = false := by
    rcases ho' with rfl | rfl | rfl | rfl <;> decide
  grind [StoreOwnBase]

/-- **The output has the flag form** when the code has it. -/
theorem flagForm_placeChain (h : ∀ i ∈ code, FlagForm i.1) :
    ∀ i ∈ placeChain keep code, FlagForm i.1 := by
  refine forall_placeChain (P := fun i => FlagForm i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  exact hj ▸ flagForm_lopn (by rcases ho' with rfl | rfl | rfl | rfl <;> decide)

/-- **The indexed operands of the output are in its accesses** when those of the code are. -/
theorem idxAcc_placeChain (h : ∀ i ∈ code, IdxAcc i.1) :
    ∀ i ∈ placeChain keep code, IdxAcc i.1 := by
  refine forall_placeChain (P := fun i => IdxAcc i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  have hb := hP ds o ss hi (by rcases ho with rfl | rfl <;> decide)
    (by rcases ho with rfl | rfl <;> decide)
  grind [IdxAcc]

/-- An instruction of a changed segment is no memory access and no compare. -/
theorem PlaceOp.quiet {i j : LinstrRM} (h : PlaceOp i j) :
    isMemB (toL j).li_i = false ∧ isCmpB (toL j).li_i = false := by
  obtain ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', -⟩ := h
  change isMemB j.1 = false ∧ isCmpB j.1 = false
  rw [hj]
  rcases ho' with rfl | rfl | rfl | rfl <;>
    exact ⟨isMemB_mn (by decide +kernel), isCmpB_mn (by decide +kernel)⟩

/-- **The output refines the code** for `cmpAccFreeB`: the instructions of a changed segment
    are no compare and no memory access. -/
theorem cmpRefines_placeChain (keep : List String) (code : List LinstrRM) :
    CmpRefines ((placeChain keep code).map toL) (code.map toL) := by
  refine cmpRefines_flatten_of_forall₂ (R := PlaceSeg (keptB keep code)) (fun i s h => ?_)
    (forall₂_placeSegs keep code)
  by_cases hs : s = [i]
  · exact hs ▸ CmpRefines.refl _
  have hi : isOpnB (toL i).li_i = true := by
    change isOpnB i.1 = true
    rcases h with h | ⟨x, ss, hi, -⟩ | ⟨o, d, a, b, c, -, hi, -⟩
    · exact absurd h hs
    · rw [hi]; rfl
    · rw [hi]; rfl
  refine cmpRefines_ops hi (fun r hr hm => ?_) (fun r hr hm => ?_)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    rcases h.mem hj with rfl | hp
    · exact hm
    · grind [PlaceOp.quiet]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    rcases h.mem hj with rfl | hp
    · exact hm
    · grind [PlaceOp.quiet]

/-! ## 2. The names the renaming keeps -/

/-- A list of instructions reads `y` before it writes it when its first instruction reads `y`,
    or does not write it and the rest reads it before it writes it. -/
theorem exists_read_cons {y : String} {i : LinstrRM} {s : List LinstrRM} :
    (∃ (t : Nat) (j : LinstrRM), (i :: s)[t]? = some j ∧ y ∈ Haxc.regReads j.1 ∧
      ∀ (t' : Nat) (j' : LinstrRM), t' < t → (i :: s)[t']? = some j' →
        y ∉ Haxc.regWrites j'.1) ↔
    y ∈ Haxc.regReads i.1 ∨ (y ∉ Haxc.regWrites i.1 ∧
      ∃ (t : Nat) (j : LinstrRM), s[t]? = some j ∧ y ∈ Haxc.regReads j.1 ∧
        ∀ (t' : Nat) (j' : LinstrRM), t' < t → s[t']? = some j' →
          y ∉ Haxc.regWrites j'.1) := by
  constructor
  · rintro ⟨t, j, hj, hr, hw⟩
    cases t with
    | zero => grind
    | succ t =>
      have h0 : y ∉ Haxc.regWrites i.1 := hw 0 i (by omega) rfl
      have h1 : ∀ t' j', t' < t → s[t']? = some j' → y ∉ Haxc.regWrites j'.1 := by grind
      grind
  · intro h
    rcases h with h | ⟨h, t, j, hj, hr, hw⟩
    · refine ⟨0, i, ?_, ?_, ?_⟩ <;> grind
    · refine ⟨t + 1, j, ?_, ?_, ?_⟩ <;> grind

/-- The names of the kept operands of a list, under a map `f` to names that gives `y` at kept
    operands only, are those of the list. -/
theorem mem_flatMap_keptOp {kept : String → Bool} {f : LOperand → List String} {y : String}
    (hf : ∀ p, y ∈ f p → keptOp kept p = true) (l : List LOperand) :
    y ∈ (l.filter (keptOp kept)).flatMap f ↔ y ∈ l.flatMap f := by
  grind

/-- **A segment satisfies `SegOK` at a kept name**: it reads the name before it writes it when
    its instruction reads the name, and writes it only when its instruction does. -/
theorem PlaceSeg.segOK {kept : String → Bool} {i : LinstrRM} {s : List LinstrRM} {y : String}
    (h : PlaceSeg kept i s) (hy : kept y = true) : SegOK y i s := by
  rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · exact segOK_of_pre (pre := []) (by simp)
  · unfold SegOK
    rw [exists_read_cons, hi]
    have h1 : y ∈ Haxc.regReads (chainPin ([.reg x].filter (keptOp kept))
        (ss.filter (keptOp kept))).1 ↔ y ∈ Haxc.regReads (.Lopn [.reg x] "ADCXHI:64" ss) := by
      simp only [chainPin, Haxc.regReads, List.mem_append]
      rw [mem_flatMap_keptOp, mem_flatMap_keptOp] <;> intro p hp <;> cases p <;>
        simp_all [keptOp]
    have h2 : y ∈ Haxc.regWrites (chainPin ([.reg x].filter (keptOp kept))
        (ss.filter (keptOp kept))).1 → y ∈ Haxc.regWrites (.Lopn [.reg x] "ADCXHI:64" ss) := by
      simp only [chainPin, Haxc.regWrites]
      grind
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro hn
      exact absurd ⟨_, _, _, hi⟩ hn
    · grind
    · grind
  · unfold SegOK twoAddr
    split_ifs <;> simp only [List.nil_append, List.cons_append, exists_read_cons] <;>
      simp [chainPin, Haxc.regReads, Haxc.regWrites, IsLopn, hi] <;> grind

/-- A name read before it is written in a block of the code is a name of `keptB`. -/
theorem keptB_of_expoP {y : String} (h : ExpoP code y) : keptB keep code y = true := by
  have := mem_exposedNames_of_expoP h
  simp [keptB, this]

/-- **`ExpoP` passes to the output.** -/
theorem expoP_placeChain {y : String} (h : ExpoP code y) : ExpoP (placeChain keep code) y :=
  expoP_flatten (forall₂_placeSegs keep code)
    (fun _ _ _ hR => hR.segOK (keptB_of_expoP h)) h

/-- **The local renaming keeps a name of the output** that is no body register, is read after
    the code, or is read before it is written in a block of the code. -/
theorem localOkK_placeChain {n : String}
    (h : regIdx? n = none ∨ n ∈ keep ∨ ExpoP code n) :
    localOkK keep (carrySplit (placeChain keep code)) n = false := by
  rcases h with h | h | h
  · simp [localOkK, localOk, h]
  · simp [localOkK, h]
  · have := mem_exposedNames_of_expoP (expoP_carrySplit (expoP_placeChain (keep := keep) h))
    simp [localOkK, localOk, this]

/-- **A kept name an instruction touches is touched in its segment.** -/
theorem PlaceSeg.touchW {kept : String → Bool} {i : LinstrRM} {s : List LinstrRM} {n : String}
    (h : PlaceSeg kept i s) (hn : kept n = true) (ht : TouchW n i.1) :
    ∃ (t : Nat) (c : LinstrRM), s[t]? = some c ∧ TouchW n c.1 := by
  have hs : ∃ c ∈ s, TouchW n c.1 := by
    obtain ⟨ds, o', ss', hw, hns⟩ := ht
    rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
    · grind [TouchW]
    · obtain ⟨rfl, rfl, rfl⟩ : ds = [.reg x] ∧ o' = "ADCXHI:64" ∧ ss' = ss := by grind
      refine ⟨_, List.mem_singleton_self _, _, _, _, rfl, ?_⟩
      rcases hns with hns | hns
      · obtain rfl : n = x := by simpa [LOperand.regName?] using hns
        simp [keptOp, hn, LOperand.regName?]
      · have hp : ∀ p, n ∈ LOperand.srcRegNames p → keptOp kept p = true := by
          intro p hp
          cases p <;> simp_all [keptOp, LOperand.srcRegNames]
        grind [mem_flatMap_keptOp]
    · obtain ⟨rfl, rfl, rfl⟩ : ds = [.reg d] ∧ o' = "ADCX:64" ∧
        ss' = [.reg a, .reg b, .reg c] := by grind
      have h4 : n = d ∨ n = a ∨ n = b ∨ n = c := by
        simpa [LOperand.regName?, LOperand.srcRegNames, or_assoc] using hns
      unfold twoAddr
      split_ifs <;> simp [TouchW, chainPin, LOperand.regName?, LOperand.srcRegNames] <;> grind
  obtain ⟨c, hc, hcn⟩ := hs
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hc
  grind

/-- **The touches of a kept name through the output and the allocation input passes**, segment
    by segment: `lo j` is the first position of the instructions that come from the instruction
    `j` of the code. -/
theorem touches_allocPrep_placeChain (keep : List String) (code : List LinstrRM) :
    ∃ lo : Nat → Nat, (∀ j j', j < j' → j' ≤ code.length → lo j < lo j')
      ∧ lo code.length = (allocPrep keep (placeChain keep code)).length
      ∧ ∀ j i n, code[j]? = some i → TouchW n i.1 → keptB keep code n = true →
        localOkK keep (carrySplit (placeChain keep code)) n = false →
        ∃ q i', lo j ≤ q ∧ q < lo (j + 1)
          ∧ (allocPrep keep (placeChain keep code))[q]? = some i' ∧ TouchW n i'.1 := by
  obtain ⟨lo, h1, h2, h3⟩ := touches_allocPrep keep (placeChain keep code)
  have hf := forall₂_placeSegs keep code
  have hl : (placeSegs keep code).length = code.length := hf.length_eq.symm
  have hne : ∀ s ∈ placeSegs keep code, s ≠ [] := by
    intro s hs
    obtain ⟨i, hi, hr⟩ := exists_mem_of_forall₂ hf hs
    have := placeSeg_segR _ i s hr
    grind
  have he : segStart (placeSegs keep code) code.length = (placeChain keep code).length := by
    simp [placeChain, ← hl, segStart_length]
  have hb : ∀ j, j ≤ code.length →
      segStart (placeSegs keep code) j ≤ (placeChain keep code).length := by
    intro j hj
    have := segStart_mono (placeSegs keep code) hj
    omega
  have hle : ∀ a b, a ≤ b → b ≤ (placeChain keep code).length → lo a ≤ lo b := by
    intro a b hab hb'
    rcases Nat.lt_or_eq_of_le hab with h | h
    · exact (h1 a b h hb').le
    · simp [h]
  refine ⟨fun j => lo (segStart (placeSegs keep code) j), ?_, ?_, ?_⟩
  · intro j j' hj hj'
    have := segStart_lt hne hj (by omega)
    grind
  · grind
  · intro j i n hi ht hk hn
    have hj : j < code.length := by grind
    obtain ⟨s, hs, hr⟩ := forall₂_getElem?_left hf hi
    obtain ⟨t, c, hc, hcn⟩ := hr.touchW hk ht
    have hts : t < s.length := by grind
    have hg := (getElem?_flatten_segStart hs hts).trans hc
    have hsu := segStart_succ hs
    have hbj := hb (j + 1) (by omega)
    obtain ⟨q, i', hq1, hq2, hq3, hq4⟩ := h3 _ c n hg hcn hn
    have h5 := hle (segStart (placeSegs keep code) j) _ (Nat.le_add_right _ t) (by omega)
    have h6 : lo (segStart (placeSegs keep code) j + t + 1) ≤
        lo (segStart (placeSegs keep code) (j + 1)) := hle _ _ (by omega) hbj
    have h7 : lo (segStart (placeSegs keep code) j) ≤ q := by omega
    have h8 : q < lo (segStart (placeSegs keep code) (j + 1)) := by omega
    grind

/-! ## 3. The names of the removed bindings -/

/-- An empty segment is that of a carry-out binding on registers. -/
def RegSeg (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [] → ∃ x a b c, i.1 = .Lopn [.reg x] "ADCXHI:64" [.reg a, .reg b, .reg c]

/-- A two-address form is a segment of any instruction. -/
theorem regSeg_twoAddr (i : LinstrRM) (o : String) (t : MemTag) (d a s : String) :
    RegSeg i (twoAddr o t d a s) :=
  fun h => absurd h (twoAddr_ne_nil o t d a s)

/-- Unchanged instructions have nonempty segments. -/
theorem regSeg_self (l : List LinstrRM) : List.Forall₂ RegSeg l (l.map ([·])) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, RegSeg]

/-- The empty segments of the later adds of a chain are those of bindings on registers. -/
theorem regSeg_linkTail {ops : FlagOps} {n : Nat} {p : String × String × String × String}
    {l r : List LinstrRM} {segs : List (List LinstrRM)}
    (h : linkTail ops keep code n p l = some (segs, r)) :
    ∃ m, l = m ++ r ∧ List.Forall₂ RegSeg m segs := by
  induction n generalizing p l segs with
  | zero => simp [linkTail] at h
  | succ n ih =>
    rcases l with _ | ⟨hi, rest⟩
    · have : segs = [] ∧ r = [] := by grind [linkTail]
      refine ⟨[], ?_, ?_⟩ <;> simp [this]
    · cases hx : carryOut? p hi.1 with
      | none =>
        have : segs = [] ∧ r = hi :: rest := by grind [linkTail]
        refine ⟨[], ?_, ?_⟩ <;> simp [this]
      | some x =>
        obtain ⟨sk, q, t, r1, segs1, hf, -, ht, rfl⟩ := linkTail_cons_some hx h
        obtain ⟨i, -, -, -, rfl⟩ := findLink_eq_some hf
        obtain ⟨m, rfl, hm⟩ := ih ht
        have h1 : RegSeg hi [] := fun _ => ⟨_, _, _, _, carryOut?_eq_some hx⟩
        have h2 := List.Forall₂.cons (regSeg_twoAddr i ops.link t q.1 q.2.1 q.2.2.1) hm
        have h3 := List.rel_append (regSeg_self sk) h2
        refine ⟨hi :: (sk ++ i :: m), by simp, .cons h1 h3⟩

/-- The empty segments of a chain are those of bindings on registers. -/
theorem regSeg_chainAt? {ops : FlagOps} {zs : List String} {p : LinstrRM}
    {rest r : List LinstrRM} {ss : List (List LinstrRM)}
    (h : chainAt? ops keep code zs p rest = some (ss, r)) :
    ∃ m, p :: rest = m ++ r ∧ List.Forall₂ RegSeg m ss := by
  have h' : ∃ q s ss', linkTail ops keep code (rest.length + 1) q rest = some (s :: ss', r) ∧
      ss = twoAddr ops.head p.2 q.1 q.2.1 q.2.2.1 :: s :: ss' := by
    unfold chainAt? at h
    grind
  obtain ⟨q, s, ss', hl, rfl⟩ := h'
  obtain ⟨m, rfl, hm⟩ := regSeg_linkTail hl
  refine ⟨p :: m, rfl, .cons (regSeg_twoAddr _ _ _ _ _ _) hm⟩

/-- The empty segments of the pass are those of bindings on registers. -/
theorem regSeg_flagChainGo {ops : FlagOps} (n : Nat) {zs : List String} {l : List LinstrRM} :
    List.Forall₂ RegSeg l (flagChainGo ops keep code n zs l) := by
  induction n generalizing zs l with
  | zero => exact regSeg_self l
  | succ n ih =>
    rcases l with _ | ⟨p, rest⟩
    · simp [flagChainGo]
    · cases h : chainAt? ops keep code zs p rest with
      | none =>
        simp only [flagChainGo, h]
        refine .cons ?_ ih
        simp [RegSeg]
      | some y =>
        obtain ⟨ss, r⟩ := y
        obtain ⟨m, hm, hs⟩ := regSeg_chainAt? h
        simp only [flagChainGo, h, hm]
        exact List.rel_append hs ih

/-- A name of `placeSeg kept i s` that is not kept is a name of the segment `s`. -/
theorem names_placeSeg {kept : String → Bool} {i j : LinstrRM} {s : List LinstrRM} {y : String}
    (hs : RegSeg i s) (hj : j ∈ placeSeg kept i s) (hy : y ∈ instrNames j.1)
    (hk : kept y = false) : ∃ j' ∈ s, y ∈ instrNames j'.1 := by
  rcases eq_or_ne s [] with rfl | h0
  · obtain ⟨x, a, b, c, hi⟩ := hs rfl
    simp only [placeSeg, hi, List.mem_singleton] at hj
    simp only [hj, chainPin, instrNames, List.mem_flatMap, List.mem_append] at hy
    grind [keptOp, opRegNames]
  · have h1 : j ∈ s ∨ ∃ c, kept c = true ∧ j = chainPin [] [.reg c] := by
      unfold placeSeg at hj
      grind
    rcases h1 with h1 | ⟨c, hc, rfl⟩
    · grind
    · have h2 : y = c := by simpa [chainPin, instrNames, opRegNames] using hy
      grind

/-- **The name of a removed carry-out binding** that the local renaming does not keep occurs in
    no instruction of the output. -/
theorem noName_placeChain_of_dropped {x : String}
    (h : Dropped x code (flagChainSegs keep code)) (hk : keptB keep code x = false) :
    NoName x (placeChain keep code) := by
  have h1 := (not_mem_names_of_dropped h).2
  have hr : List.Forall₂ RegSeg code (flagChainSegs keep code) := regSeg_flagChainGo _
  intro j hj hx
  obtain ⟨s', hs', hjs⟩ := List.mem_flatten.mp hj
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hs'
  have hn1 : n < code.length ∧ n < (flagChainSegs keep code).length := by
    simpa [placeSegs] using hn
  have h2 : RegSeg code[n] (flagChainSegs keep code)[n] := by
    simpa using (List.forall₂_iff_get.mp hr).2 n hn1.1 hn1.2
  have h3 : j ∈ placeSeg (keptB keep code) code[n] (flagChainSegs keep code)[n] := by
    simpa [placeSegs] using hjs
  obtain ⟨j', hj', hx'⟩ := names_placeSeg h2 h3 hx hk
  have h4 : j' ∈ flagChain keep code := List.mem_flatten.mpr ⟨_, List.getElem_mem hn1.2, hj'⟩
  grind [NoName]

/-! ## 4. The certificate of definite assignment -/

/-- A name an instruction reads or writes is one of its names. -/
theorem mem_instrNames_of_use_or_def {w : LinstrR} {y : String}
    (h : y ∈ useNames w ∨ y ∈ defNames w) : y ∈ instrNames w := by
  have ho : ∀ p : LOperand, y ∈ opNames p → y ∈ opRegNames p := by
    intro p hp
    cases p <;> simp_all [opNames, opRegNames]
  cases w <;> simp only [useNames, defNames, instrNames, List.mem_flatMap] at h ⊢ <;> grind

/-- The form `PlaceSeg` with the origin of a liveness instruction in place of a carry-out
    binding: the name of the binding is kept, or occurs nowhere in `out`. -/
def PlaceSegN (kept : String → Bool) (out : List LinstrRM) (i : LinstrRM)
    (s : List LinstrRM) : Prop :=
  PlaceSeg kept i s ∧ ∀ x ss, i.1 = .Lopn [.reg x] "ADCXHI:64" ss →
    s = [i] ∨ kept x = true ∨ NoName x out

/-- The segments of `placeChain` have the form `PlaceSegN` at the output. -/
theorem forall₂_placeSegsN (keep : List String) (code : List LinstrRM) :
    List.Forall₂ (PlaceSegN (keptB keep code) (placeChain keep code)) code
      (placeSegs keep code) := by
  have h1 := List.forall₂_iff_get.mp (forall₂_placeSegs keep code)
  have h2 := List.forall₂_iff_get.mp (forall₂_flagChainSegs keep code)
  refine List.forall₂_iff_get.mpr ⟨h1.1, fun n hn hn' => ⟨h1.2 n hn hn', ?_⟩⟩
  intro x ss hi
  have hn2 : n < (flagChainSegs keep code).length := by grind
  have h3 := h2.2 n hn hn2
  have h4 : (placeSegs keep code).get ⟨n, hn'⟩ = placeSeg (keptB keep code) (code.get ⟨n, hn⟩)
      ((flagChainSegs keep code).get ⟨n, hn2⟩) := by simp [placeSegs]
  rw [h4]
  rcases h3 with h3 | ⟨h3, -⟩ | ⟨o, d, a, b, c, -, hi', -⟩
  · refine Or.inl ?_
    simp only [h3, placeSeg]
    grind
  · have hz : (code.get ⟨n, hn⟩, []) ∈ code.zip (flagChainSegs keep code) := by
      grind [List.mem_iff_getElem]
    have hd : Dropped x code (flagChainSegs keep code) := ⟨_, ss, hz, hi⟩
    have := noName_placeChain_of_dropped hd
    grind
  · grind

/-- **The reads of a segment**: a name an instruction of the segment reads is read by its
    instruction or written by the instruction directly before it in the segment. -/
theorem PlaceSeg.use {kept : String → Bool} {i y : LinstrRM} {s : List LinstrRM} {t : Nat}
    {r : String} (h : PlaceSeg kept i s) (ht : s[t]? = some y) (hr : r ∈ useNames y.1) :
    r ∈ useNames i.1 ∨ ∃ t0 y', t = t0 + 1 ∧ s[t0]? = some y' ∧ IsLopn y' ∧
      r ∈ defNames y'.1 := by
  rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · grind
  · refine Or.inl ?_
    have : y = chainPin ([.reg x].filter (keptOp kept)) (ss.filter (keptOp kept)) := by grind
    simp only [this, chainPin, useNames, hi, List.mem_flatMap] at hr ⊢
    grind
  · unfold twoAddr at ht ⊢
    rcases t with _ | _ | _ | t <;> split_ifs at ht ⊢ <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        List.nil_append, List.cons_append, Option.some.injEq, reduceCtorEq] at ht <;>
      subst ht <;> simp [useNames, opNames, hi, defNames, IsLopn, chainPin] at hr ⊢ <;> grind

/-- **The writes of a segment**: the last instruction of the segment writes every name its
    instruction writes, unless it is a carry-out binding whose name is not kept. -/
theorem PlaceSeg.def_last {kept : String → Bool} {i y : LinstrRM} {s : List LinstrRM} {t : Nat}
    {r : String} (h : PlaceSeg kept i s) (ht : s[t]? = some y) (hl : t + 1 = s.length)
    (hr : r ∈ defNames i.1) :
    r ∈ defNames y.1 ∨ ∃ ss, i.1 = .Lopn [.reg r] "ADCXHI:64" ss ∧ kept r = false := by
  rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · grind
  · have hx : r = x := by simpa [hi, defNames, opNames] using hr
    have : y = chainPin ([.reg x].filter (keptOp kept)) (ss.filter (keptOp kept)) := by grind
    cases hk : kept x <;> simp [this, chainPin, defNames, opNames, keptOp, hk, hx, hi]
  · refine Or.inl ?_
    have hx : r = d := by simpa [hi, defNames, opNames] using hr
    have hy : (twoAddr o i.2 d a b).getLast? = some y := by
      grind [twoAddr_ne_nil]
    unfold twoAddr at hy
    split_ifs at hy <;> simp only [List.getLast?_singleton, List.getLast?_cons_cons,
      Option.some.injEq] at hy <;> subst hy <;> simp [defNames, opNames, hx]

end CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
