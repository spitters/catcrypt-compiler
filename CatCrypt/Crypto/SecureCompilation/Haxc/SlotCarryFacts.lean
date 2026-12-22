/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.SlotCarry
public import CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgPrint
public import CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap

/-!
# The two-source carry adds on registers and the facts of a printed body

The pass `SlotCarry.slotCarryBody` replaces each two-source carry add with a stack slot by an add
on registers between moves through `R15`, `RBX` and a new slot (`SlotCarry.parkSlot`). This
module proves that it keeps the facts about a printed body that the region route uses.

## Main definitions

* `carryScratchFreeB`: no array access reads its base through `R15` across a carry add with a
  slot, or through `RBX` across a carry add of two slots.

## Main results

* `goodName_parkSlot`, `faB_parkSlot`, `slotArr_parkSlot`: the new slot is no cell name, no
  stack-argument name, no frame array and no array slot.
* `namesI_slotCarryBody`, `slotReader_slotCarryBody`, `cellBaseFreeB_slotCarryBody`: the names,
  the readers of save slots and the bases of the accesses.
* `faSlotsOf_slotCarryBody`, `slotArrR_slotCarryBody`, `baseRF_slotCarryBody`: the slot map and
  the entry bases at a sublist of the output, for instance its frame trim, when the body has no
  frame-array name.
* `physImgB_slotCarryBody`: the pass keeps the class `physImgB` under `carryScratchFreeB`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.SlotCarryFacts

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem (slotMov?)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.SlotCarry
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgEmit
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgPass
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgFold
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgPrint

/-! ## 1. The new slot -/

/-- The new slot is no frame-array name. -/
@[simp, grind =] theorem faB_parkSlot (b : Lcmd) : faB (parkSlot b) = false := faB_k _

/-- The new slot is no save slot. -/
@[simp, grind =] theorem hasPrefix_qsave_parkSlot (b : Lcmd) :
    hasPrefix (parkSlot b) "qsave." = false := hasPrefix_qsave_k _

/-- **The new slot is no cell name and no stack-argument name**, so it is a good name
    (`FieldDomComplete.GoodName`). -/
theorem goodName_parkSlot (b : Lcmd) :
    (∀ A o, parkSlot b = memName A o → A = "R14") ∧ abiStackOff? (parkSlot b) = none := by
  constructor
  · intro A o h
    have h1 := (memName_prefix A o).1
    rw [← h] at h1
    simp [parkSlot, hasPrefix, String.toList_append] at h1
  · unfold abiStackOff? parkSlot
    simp [String.toList_append]

/-- The new slot is no array slot, when every array slot is a `qsave.` slot or a frame
    array. -/
theorem slotArr_parkSlot {slotArr : String → Option (String × Nat)}
    (hq : ∀ q, (slotArr q).isSome = true → hasPrefix q "qsave." = true ∨ faB q = true)
    (b : Lcmd) : slotArr (parkSlot b) = none :=
  slotArr_none_of_prefix hq (hasPrefix_qsave_parkSlot b) (faB_parkSlot b)

/-! ## 2. The names and the readers of save slots -/

/-- **A predicate of the names** that holds on the names of the body, on `R15`, on `RBX` and on
    the new slot holds on the names of the output. -/
theorem namesI_slotCarryBody {G : String → Prop} (h15 : G "R15") (hbx : G "RBX") {b : Lcmd}
    (hp : G (parkSlot b)) (h : ∀ j ∈ b, ∀ n ∈ instrNames j.li_i, G n) :
    ∀ j ∈ slotCarryBody b, ∀ n ∈ instrNames j.li_i, G n := by
  intro j hj n hn
  have := mem_names_slotCarryBody hj hn
  grind

/-- An instruction that is no carry add with a slot is an instruction of the output. -/
theorem mem_slotCarryBody_of_none {b : Lcmd} {i : Linstr} (hi : i ∈ b)
    (h : tiedCarry? i.li_i = none) : i ∈ slotCarryBody b :=
  List.mem_flatMap.mpr ⟨i, hi, by simp [slotCarryInstr_of_none h]⟩

/-- **A reader of the save slot of `R`** in the body (`FieldDomComplete.SlotReader`) is one in
    the output. -/
theorem slotReader_slotCarryBody {b : Lcmd} {R : String}
    (h : ∃ i ∈ b, ∃ d o, i.li_i = .Lopn [.reg d] o [.reg (slotOfReg R)] ∧
      (o = "MOVQ" ∨ o = "MOV:64") ∧ d ≠ slotOfReg R) :
    ∃ i ∈ slotCarryBody b, ∃ d o, i.li_i = .Lopn [.reg d] o [.reg (slotOfReg R)] ∧
      (o = "MOVQ" ∨ o = "MOV:64") ∧ d ≠ slotOfReg R := by
  obtain ⟨i, hi, d, o, he, hr⟩ := h
  exact ⟨i, mem_slotCarryBody_of_none hi (by rw [he]; rfl), d, o, he, hr⟩

/-- **No access of the output has a cell name as its base** when none of the body has. -/
theorem cellBaseFreeB_slotCarryBody {b : Lcmd} (h : cellBaseFreeB b = true) :
    cellBaseFreeB (slotCarryBody b) = true := by
  unfold cellBaseFreeB at h ⊢
  rw [List.all_eq_true] at h ⊢
  refine forall_slotCarryBody h fun i _ j hop _ => ?_
  cases hop with
  | mov d s x y hi hx hy hs hj => subst hj; simp [movOp, isArrImmB]
  | adc d s x y hi hx hy hsx hsy hj => subst hj; simp [adcOp, isArrImmB]

/-! ## 3. The frame arrays -/

section NoFa

open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (bodyNamesI)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotArrOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW (baseR)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (faSlotsOf slotArrR baseRF)

/-- **The output has no frame-array name** when the body has none
    (`FrameNoFaPrinted.NoFaI`). -/
theorem noFa_slotCarryBody {b : Lcmd} (h : ∀ j ∈ b, ∀ n ∈ instrNames j.li_i, faB n = false) :
    ∀ j ∈ slotCarryBody b, ∀ n ∈ instrNames j.li_i, faB n = false :=
  namesI_slotCarryBody (by decide +kernel) (by decide +kernel) (faB_parkSlot b) h

/-- A sublist of the output, for instance its frame trim, has no frame-array name when the
    body has none. -/
theorem noFa_sublist_slotCarryBody {b c : Lcmd} (hc : c.Sublist (slotCarryBody b))
    (h : ∀ j ∈ b, ∀ n ∈ instrNames j.li_i, faB n = false) :
    ∀ q ∈ bodyNamesI c, faB q = false := by
  intro q hq
  obtain ⟨j, hj, hn⟩ := List.mem_flatMap.mp hq
  exact noFa_slotCarryBody h j (hc.subset hj) q hn

/-- **A sublist of the output has no frame array** when the body has no frame-array name. -/
theorem faSlotsOf_slotCarryBody {b c : Lcmd} (hc : c.Sublist (slotCarryBody b))
    (h : ∀ j ∈ b, ∀ n ∈ instrNames j.li_i, faB n = false) : faSlotsOf c = [] :=
  FrameSlotMap.faSlotsOf_eq_nil (noFa_sublist_slotCarryBody hc h)

/-- **The slot map with frame arrays at a sublist of the output is `slotArrOf`** when the body
    has no frame-array name. -/
theorem slotArrR_slotCarryBody (σ : AbiLayout) (nm : String → String) {b c : Lcmd}
    (hc : c.Sublist (slotCarryBody b))
    (h : ∀ j ∈ b, ∀ n ∈ instrNames j.li_i, faB n = false) :
    slotArrR σ nm c = slotArrOf σ nm :=
  FrameSlotMap.slotArrR_eq_of_nil σ nm (faSlotsOf_slotCarryBody hc h)

/-- **The entry bases with frame arrays at a sublist of the output are `baseR`** when the body
    has no frame-array name. -/
theorem baseRF_slotCarryBody (σ : AbiLayout) (sa : Ascent.AddrMem.AState)
    (ps : List (String × String)) {b c : Lcmd} (hc : c.Sublist (slotCarryBody b))
    (h : ∀ j ∈ b, ∀ n ∈ instrNames j.li_i, faB n = false) :
    baseRF σ sa ps c = baseR σ sa ps :=
  FrameSlotMap.baseRF_eq_of_noFa σ sa ps (noFa_sublist_slotCarryBody hc h)

end NoFa

/-! ## 4. The reload scan across a carry add -/

section PhysImg

variable {slotArr : String → Option (String × Nat)}

/-- The instruction `r` at position `m` of the segment `c` is no indexed access and no
    constant-index array write, or the reload scan of the base of its first source does not
    carry the name `y` out of `c` (`scanExit`). -/
def baseAvoidsB (slotArr : String → Option (String × Nat)) (y : String) (c : Lcmd) (m : Nat)
    (r : LinstrR) : Bool :=
  !(isAccB r || isArrImmB r) ||
    match r with
    | .Lopn _ _ (.arrIdx x _ _ :: _) => scanExit slotArr c m x != some y
    | .Lopn _ _ (.reg x :: _) => !isArrImmB r || scanExit slotArr c m x != some y
    | _ => true

/-- At an access that satisfies `baseAvoidsB`, the scan of every base (`AccBase`) does not carry
    `y` out of the segment. -/
theorem baseAvoidsB_base {y : String} {c : Lcmd} {m : Nat} {r : LinstrR} {x : String}
    (h : baseAvoidsB slotArr y c m r = true) (ha : (isAccB r || isArrImmB r) = true)
    (hx : AccBase x r) : scanExit slotArr c m x ≠ some y := by
  rcases hx with ⟨ds, o, z, ss, rfl⟩ | ⟨ds, o, ss, rfl, hai⟩
  · simpa [baseAvoidsB, ha] using h
  · simpa [baseAvoidsB, ha, hai] using h

/-- At every carry add `ADCX:64 d, [d, s]` with a slot, the reload scan of the base of no later
    array access carries `R15` to the position after the add, nor `RBX` when both operands are
    slots: the instructions in place of the add write `R15`, and those at two slots save `RBX`
    in a slot `k.N` and restore it, which ends the scan of `RBX`. -/
def carryScratchFreeB (slotArr : String → Option (String × Nat)) (body : Lcmd) : Bool :=
  (List.range body.length).all fun k =>
    match body[k]? with
    | some i =>
        match tiedCarry? i.li_i with
        | some (d, s) =>
            (List.range (body.drop (k + 1)).length).all fun m =>
              match (body.drop (k + 1))[m]? with
              | some j => baseAvoidsB slotArr "R15" (body.drop (k + 1)) m j.li_i &&
                  (!(isSlot d && isSlot s) ||
                    baseAvoidsB slotArr "RBX" (body.drop (k + 1)) m j.li_i)
              | none => true
        | none => true
    | none => true

/-- A body without a carry add with a slot satisfies `carryScratchFreeB`. -/
theorem carryScratchFreeB_of_none {b : Lcmd} (h : ∀ i ∈ b, tiedCarry? i.li_i = none) :
    carryScratchFreeB slotArr b = true := by
  unfold carryScratchFreeB
  rw [List.all_eq_true]
  intro k _
  cases hk : b[k]? with
  | none => rfl
  | some i => simp [h i (List.mem_of_getElem? hk)]

/-- `carryScratchFreeB` at a carry add `i` and a later array access `j` with the base `x`. -/
theorem carryScratchFreeB_split {A₁ A₂ C : Lcmd} {i j : Linstr} {d s x : String}
    (h : carryScratchFreeB slotArr (A₁ ++ i :: (A₂ ++ j :: C)) = true)
    (hi : tiedCarry? i.li_i = some (d, s)) (ha : (isAccB j.li_i || isArrImmB j.li_i) = true)
    (hx : AccBase x j.li_i) :
    scanExit slotArr A₂ A₂.length x ≠ some "R15" ∧
      ((isSlot d && isSlot s) = true → scanExit slotArr A₂ A₂.length x ≠ some "RBX") := by
  have h1 := List.all_eq_true.mp h A₁.length (List.mem_range.mpr (by simp))
  have hd : (A₁ ++ i :: (A₂ ++ j :: C)).drop (A₁.length + 1) = A₂ ++ j :: C := by simp
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, hi, hd,
    List.all_eq_true, List.mem_range] at h1
  have h2 := h1 A₂.length (by simp)
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
    Bool.and_eq_true] at h2
  have hs := fun y => scanExit_append_left slotArr A₂ (j :: C) A₂.length y le_rfl
  have h3 := baseAvoidsB_base h2.1 ha hx
  rw [hs] at h3
  refine ⟨h3, fun hb => ?_⟩
  have h4 := h2.2
  simp only [hb, Bool.not_true, Bool.false_or] at h4
  have h5 := baseAvoidsB_base h4 ha hx
  rwa [hs] at h5

/-- A segment of operations, each with a single destination that is neither `x` nor an array
    slot, passes the reload scan of `x`. -/
theorem scanExit_pass {x : String} (L : Lcmd)
    (h : ∀ r ∈ L, ∃ e o ss, r.li_i = .Lopn [.reg e] o ss ∧ e ≠ x ∧ slotArr e = none) :
    scanExit slotArr L L.length x = some x := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L r ih =>
    obtain ⟨e, o, ss, hr, hne, hs⟩ := h r (by simp)
    have h1 : scanExit slotArr [r] 1 x = some x := by
      simp only [scanExit, List.getElem?_cons_zero]
      cases hm : slotMov? r.li_i with
      | none => simp [hr, dstHitB, hne, hs]
      | some p =>
        obtain ⟨d, q⟩ := p
        have hd : d = e := by
          rcases slotMov?_shape hm with h' | h' <;> grind
        simp [hd, hne, hs]
    rw [List.length_append, List.length_singleton, scanExit_snoc, h1]
    exact ih fun r' hr' => h r' (by simp [hr'])

/-- The instructions in place of a carry add are operations with one destination: the
    destination of the add or `R15`, or, at two slots, `RBX` or the new slot. -/
theorem carrySeg_dst {park d s : String} {ii : Nat} {r : Linstr}
    (h : r ∈ carrySeg park ii d s) : ∃ e o ss, r.li_i = .Lopn [.reg e] o ss ∧
      (e = d ∨ e = "R15" ∨ ((isSlot d && isSlot s) = true ∧ (e = "RBX" ∨ e = park))) := by
  unfold carrySeg at h
  split_ifs at h with h1 h2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    (repeat' rcases h with h | h) <;> exact ⟨_, _, _, rfl, by simp [*]⟩

/-- The scan of a carry add with a slot passes every name other than its destination, and has no
    result at its destination. -/
theorem scan_tiedCarry {j : Linstr} {d s : String} (hs : tiedCarry? j.li_i = some (d, s))
    (hd : slotArr d = none) (x : String) :
    (x = d ∧ scanExit slotArr [j] 1 x = none ∧ reloadOf slotArr [j] 1 x = none) ∨
      (x ≠ d ∧ scanExit slotArr [j] 1 x = some x) := by
  have hj := (tiedCarry?_eq_some.mp hs).1
  rcases eq_or_ne x d with hx | hx
  · left
    subst hx
    simp [scanExit, reloadOf, hj, slotMov?, dstHitB, faLoadInto?, faLoad?]
  · right
    simp [scanExit, hj, slotMov?, dstHitB, hd, hx, Ne.symm hx]

/-- One step of the reload scan carries the same name, or the source of a move. -/
theorem scanExit_one {j : Linstr} {x y : String} (h : scanExit slotArr [j] 1 x = some y) :
    y = x ∨ ∃ d, slotMov? j.li_i = some (d, y) := by
  simp only [scanExit, List.getElem?_cons_zero] at h
  grind

/-- **The reload scan through the pass.** Let the reload scan of `x` from the end of `A` carry
    no `R15` to the position after a carry add with a slot, and no `RBX` when both operands of
    the add are slots. Then the scan of `x` from the end of the output on `A` finds the slot
    that the scan from the end of `A` finds. -/
theorem reloadOf_slotCarry {park : String} (h15 : slotArr "R15" = none)
    (hbx : slotArr "RBX" = none) (hpark : slotArr park = none) (A : Lcmd) :
    ∀ (x : String) {q : String}, x ≠ park →
      (∀ i ∈ A, ∀ d s, slotMov? i.li_i = some (d, s) → s ≠ park) →
      (∀ i ∈ A, ∀ d s, tiedCarry? i.li_i = some (d, s) → slotArr d = none) →
      (∀ A₁ i A₂ d s, A = A₁ ++ i :: A₂ → tiedCarry? i.li_i = some (d, s) →
        scanExit slotArr A₂ A₂.length x ≠ some "R15" ∧
          ((isSlot d && isSlot s) = true → scanExit slotArr A₂ A₂.length x ≠ some "RBX")) →
      reloadOf slotArr A A.length x = some q →
      reloadOf slotArr (A.flatMap (slotCarryInstr park))
        (A.flatMap (slotCarryInstr park)).length x = some q := by
  induction A using List.reverseRecOn with
  | nil => intro x q _ _ _ _ h; cases h
  | append_singleton A j ih =>
    intro x q hx hmov hdst hno h
    have hmv : ∀ y, scanExit slotArr [j] 1 x = some y →
        reloadOf slotArr A A.length y = some q →
        reloadOf slotArr (A.flatMap (slotCarryInstr park))
          (A.flatMap (slotCarryInstr park)).length y = some q := by
      intro y hy hy'
      have hyp : y ≠ park := by
        rcases scanExit_one hy with rfl | ⟨d, hm⟩
        · exact hx
        · exact hmov j (by simp) d y hm
      refine ih y hyp (fun i hi => hmov i (by simp [hi])) (fun i hi => hdst i (by simp [hi]))
        (fun A₁ i A₂ d s hA hs => ?_) hy'
      have h1 := hno A₁ i (A₂ ++ [j]) d s (by rw [hA]; simp) hs
      rw [List.length_append, List.length_singleton, scanExit_snoc, hy] at h1
      exact h1
    have hfl : (A ++ [j]).flatMap (slotCarryInstr park) =
        A.flatMap (slotCarryInstr park) ++ slotCarryInstr park j := by simp
    rw [List.length_append, List.length_singleton, reloadOf_snoc] at h
    cases hs : tiedCarry? j.li_i with
    | none =>
      rw [hfl, slotCarryInstr_of_none hs, List.length_append, List.length_singleton,
        reloadOf_snoc]
      cases he : scanExit slotArr [j] 1 x with
      | none => rw [he] at h; exact h
      | some y => rw [he] at h; exact hmv y he h
    | some p =>
      obtain ⟨d, s⟩ := p
      have hd := hdst j (by simp) d s hs
      obtain ⟨hn1, hn2⟩ := hno A j [] d s rfl hs
      simp only [List.length_nil, scanExit, ne_eq, Option.some.injEq] at hn1 hn2
      have hsc := scan_tiedCarry hs hd x
      have hpass : scanExit slotArr (slotCarryInstr park j) (slotCarryInstr park j).length x =
          some x := by
        refine scanExit_pass _ fun r hr => ?_
        simp only [slotCarryInstr, hs] at hr
        obtain ⟨e, o, ss, he, hc⟩ := carrySeg_dst hr
        refine ⟨e, o, ss, he, ?_, ?_⟩ <;> grind
      have hj : scanExit slotArr [j] 1 x = some x := by
        grind
      rw [hj] at h
      have h2 := reloadOf_append_scanExit slotArr (A.flatMap (slotCarryInstr park))
        (slotCarryInstr park j) (slotCarryInstr park j).length x
      rw [hpass] at h2
      rw [hfl, List.length_append, h2]
      exact hmv x hj h

/-- The reload scan of the new slot over instructions of the body has no result. -/
theorem reloadOf_parkSlot {b A : Lcmd} (h : ∀ i ∈ A, i ∈ b) :
    reloadOf slotArr A A.length (parkSlot b) = none := by
  have h1 := congrFun (reloadOf_eq_provF (slotArr := slotArr) A A.length le_rfl) (parkSlot b)
  have h2 : ∀ j ∈ A, ∀ d s, slotMov? j.li_i = some (d, s) → d ≠ parkSlot b := by
    rintro j hj d s hs rfl
    rcases slotMov?_shape hs with h' | h' <;> exact parkSlot_not_mem (h j hj) h' (by simp)
  have h3 : ∀ j ∈ A, faLoadInto? slotArr (parkSlot b) j.li_i = none := by
    intro j hj
    by_contra hne
    obtain ⟨q, hl⟩ := Option.ne_none_iff_exists'.mp hne
    have h' := (faLoad?_eq_some.1 (faLoadInto?_eq_some.1 hl)).1
    exact parkSlot_not_mem (h j hj) h' (by simp)
  grind [provF_none_of_not_movInto]

/-- **The pass keeps the image class.** Let every array slot be a `qsave.` slot or a frame
    array, and let the reload scan of the base of no array access carry `R15`, or `RBX` at two
    slots, to the position after an earlier carry add with a slot (`carryScratchFreeB`). Then
    the output on a body in the class is in the class. -/
theorem physImgB_slotCarryBody
    (hq : ∀ q, (slotArr q).isSome = true → hasPrefix q "qsave." = true ∨ faB q = true)
    {b : Lcmd} (hfree : carryScratchFreeB slotArr b = true) (h : physImgB slotArr b = true) :
    physImgB slotArr (slotCarryBody b) = true := by
  have h15 : slotArr "R15" = none := slotArr_none_of_prefix hq (by decide)
  have hbx : slotArr "RBX" = none := slotArr_none_of_prefix hq (by decide)
  have hpark := slotArr_parkSlot hq b
  have hdst : ∀ i ∈ b, ∀ d s, tiedCarry? i.li_i = some (d, s) → slotArr d = none := by
    intro i hi d s hs
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
    have hw := (physImgB_getElem h hk).2
    rw [(tiedCarry?_eq_some.mp hs).1] at hw
    exact slotArr_of_slotWriteB (by simp [slotMov?]) hw
  have hmov : ∀ i ∈ b, ∀ d s, slotMov? i.li_i = some (d, s) → s ≠ parkSlot b := by
    intro i hi d s hs
    rintro rfl
    rcases slotMov?_shape hs with h' | h' <;> exact parkSlot_not_mem hi h' (by simp)
  refine physImgB_of_embed h fun k r hk => ?_
  obtain ⟨A, i, C, o, hb, rfl, hr⟩ := flatMap_getElem?_split b k r hk
  have hpos : b[A.length]? = some i := by rw [hb]; simp
  cases hs : tiedCarry? i.li_i with
  | some p =>
    obtain ⟨d, s⟩ := p
    left
    have hd := hdst i (by rw [hb]; simp) d s hs
    rcases mem_slotCarryInstr (isSlot_parkSlot b) (List.mem_of_getElem? hr) with ⟨-, h0⟩ | hop
    · rw [hs] at h0; cases h0
    · cases hop with
      | mov d' s' x y hi hx hy hsl hj =>
        have hxn : slotArr x = none := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          grind
        subst hj
        exact ⟨isAccB_mov (Or.inr (Or.inl rfl)), isArrImmB_mov (Or.inr (Or.inl rfl)),
          slotWriteB_of_dstOk (dstOk_single hxn) _ _⟩
      | adc d' s' x y hi hx hy hsx hsy hj =>
        have hxn : slotArr x = none := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          grind
        subst hj
        exact ⟨isAccB_lopn (by decide +kernel) (by decide +kernel),
          isArrImmB_of_untagCaret_ne ⟨by decide +kernel, by decide +kernel⟩ _ _,
          slotWriteB_of_dstOk (dstOk_single hxn) _ _⟩
  | none =>
    have hfl : slotCarryBody b = A.flatMap (slotCarryInstr (parkSlot b)) ++
        (i :: C.flatMap (slotCarryInstr (parkSlot b))) := by
      unfold slotCarryBody
      generalize parkSlot b = park
      rw [hb, List.flatMap_append, List.flatMap_cons, slotCarryInstr_of_none hs]
      rfl
    rw [slotCarryInstr_of_none hs] at hr
    cases o with
    | succ o => simp at hr
    | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    have hAb : ∀ j ∈ A, j ∈ b := fun j hj => by rw [hb]; simp [hj]
    have hent : ∀ R, entryRegB b A.length R = true → entryRegB (slotCarryBody b)
        ((A.flatMap (slotCarryInstr (parkSlot b))).length + 0) R = true := by
      intro R hR
      unfold entryRegB at hR
      rw [hb, List.take_left' rfl, List.all_eq_true] at hR
      have hA : A.flatMap (slotCarryInstr (parkSlot b)) = A := by
        have e : ∀ j ∈ A, slotCarryInstr (parkSlot b) j = [j] := by
          intro j hj
          refine slotCarryInstr_of_none ?_
          by_contra hne
          obtain ⟨⟨d, s⟩, hjs⟩ := Option.ne_none_iff_exists'.mp hne
          have h1 := hR j hj
          rw [(tiedCarry?_eq_some.mp hjs).1] at h1
          simp [slotMov?] at h1
        rw [List.flatMap_congr e]
        simp
      unfold entryRegB
      rw [hfl, hA, Nat.add_zero, List.take_left' rfl, List.all_eq_true]
      exact hR
    cases hacc : (isAccB i.li_i || isArrImmB i.li_i) with
    | false =>
      simp only [Bool.or_eq_false_iff] at hacc
      exact Or.inl ⟨hacc.1, hacc.2, slotWriteB_mono hent _ (physImgB_getElem h hpos).2⟩
    | true =>
    refine Or.inr ⟨A.length, hpos, fun x hx ha => ?_, Or.inl hent⟩
    rw [hb, accArr_append_left _ _ _ _ _ le_rfl] at ha
    rw [hfl, Nat.add_zero, accArr_append_left _ _ _ _ _ le_rfl]
    simp only [accArr] at ha ⊢
    cases hq1 : reloadOf slotArr A A.length x with
    | none => simp [hq1] at ha
    | some q =>
      have hxp : x ≠ parkSlot b := by
        rintro rfl
        rw [reloadOf_parkSlot hAb] at hq1
        cases hq1
      rw [hq1] at ha
      rw [reloadOf_slotCarry h15 hbx hpark A x hxp (fun j hj => hmov j (hAb j hj))
        (fun j hj => hdst j (hAb j hj)) (fun A₁ j A₂ d s hA hj => ?_) hq1]
      · exact ha
      · have hb' : b = A₁ ++ j :: (A₂ ++ i :: C) := by rw [hb, hA]; simp
        rw [hb'] at hfree
        exact carryScratchFreeB_split hfree hj hacc hx

end PhysImg

end CatCrypt.Crypto.SecureCompilation.Haxc.SlotCarryFacts
