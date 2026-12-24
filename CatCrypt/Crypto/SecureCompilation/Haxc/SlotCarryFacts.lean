/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.SlotCarry
public import CatCrypt.Crypto.SecureCompilation.X86Backend.FrameLeaWiden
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
open CatCrypt.Crypto.SecureCompilation.X86Backend.FrameLeaWiden (widenLeas widenAt widenLea
  zeroOp faLeaDst? faLeaDst?_eq_some mem_names_widenLeas sublist_widenLeas forall_widenLeas
  widenAt_cons widenLeas_cases mem_widenAt)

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

/-- An instruction of the body that the pass keeps is in the output. -/
theorem mem_slotCarryBody_of_none {b : Lcmd} {i : Linstr} (hi : i ∈ b)
    (h : Kept i.li_i) : i ∈ slotCarryBody b :=
  List.mem_flatMap.mpr ⟨i, hi, by simp [slotCarryInstr_of_none h]⟩

/-- **A reader of the save slot of `R`** in the body is one in the output. -/
theorem slotReader_slotCarryBody {b : Lcmd} {R : String}
    (h : ∃ i ∈ b, ∃ d o, i.li_i = .Lopn [.reg d] o [.reg (slotOfReg R)] ∧
      (o = "MOVQ" ∨ o = "MOV:64") ∧ d ≠ slotOfReg R) :
    ∃ i ∈ slotCarryBody b, ∃ d o, i.li_i = .Lopn [.reg d] o [.reg (slotOfReg R)] ∧
      (o = "MOVQ" ∨ o = "MOV:64") ∧ d ≠ slotOfReg R := by
  obtain ⟨i, hi, d, o, he, hr⟩ := h
  exact ⟨i, mem_slotCarryBody_of_none hi (by rw [he]; grind [tiedCarry?, carryOut?]),
    d, o, he, hr⟩

/-- **No access of the output has a cell name as its base** when none of the body has. -/
theorem cellBaseFreeB_slotCarryBody {b : Lcmd} (h : cellBaseFreeB b = true) :
    cellBaseFreeB (slotCarryBody b) = true := by
  unfold cellBaseFreeB at h ⊢
  rw [List.all_eq_true] at h ⊢
  refine forall_slotCarryBody h fun i _ j hop hP => ?_
  cases hop with
  | mov d s x y hi hx hy hs hj => subst hj; simp [movOp, isArrImmB]
  | adc d s x y hi hx hy hsx hsy hj => subst hj; simp [adcOp, isArrImmB]
  | out d ss hi hj =>
    subst hj
    rw [(carryOut?_eq_some.mp hi).1] at hP
    cases ss with
    | nil => rfl
    | cons a ss => cases a <;> first | rfl | exact hP
  | outMov d ss hi hj => subst hj; simp [movOp, isArrImmB]

/-! ## 3. The frame arrays -/

section NoFa

open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (bodyNamesI)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotArrOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW (baseR)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (faSlotsOf slotArrR baseRF)

/-- **The output has no frame-array name** when the body has none. -/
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

/-- The registers that the segment of an instruction writes besides its destination: `R15` at a
    carry add with a slot and at a carry-out into a slot, and also `RBX` at a carry add of two
    slots. -/
def scratchesOf (i : LinstrR) : List String :=
  match tiedCarry? i with
  | some (d, s) => if (isSlot d && isSlot s) = true then ["R15", "RBX"] else ["R15"]
  | none => if (carryOut? i).isSome then ["R15"] else []

/-- At every carry add with a slot and every carry-out into a slot, the reload scan of the base
    of no later array access carries a register of `scratchesOf` to the position after the
    instruction: the segment of the instruction writes these registers. -/
def carryScratchFreeB (slotArr : String → Option (String × Nat)) (body : Lcmd) : Bool :=
  (List.range body.length).all fun k =>
    match body[k]? with
    | some i =>
        (scratchesOf i.li_i).all fun y =>
          (List.range (body.drop (k + 1)).length).all fun m =>
            match (body.drop (k + 1))[m]? with
            | some j => baseAvoidsB slotArr y (body.drop (k + 1)) m j.li_i
            | none => true
    | none => true

/-- The scratch registers are `R15` and `RBX`. -/
theorem scratchesOf_mem {i : LinstrR} {y : String} (h : y ∈ scratchesOf i) :
    y = "R15" ∨ y = "RBX" := by
  unfold scratchesOf at h
  grind

/-- A body that the pass keeps satisfies `carryScratchFreeB`. -/
theorem carryScratchFreeB_of_none {b : Lcmd} (h : ∀ i ∈ b, Kept i.li_i) :
    carryScratchFreeB slotArr b = true := by
  unfold carryScratchFreeB
  rw [List.all_eq_true]
  intro k _
  cases hk : b[k]? with
  | none => simp
  | some i =>
    have hi := h i (List.mem_of_getElem? hk)
    simp [scratchesOf, hi.1, hi.2]

/-- `carryScratchFreeB` at an instruction `i` and a later array access `j` with the base
    `x`. -/
theorem carryScratchFreeB_split {A₁ A₂ C : Lcmd} {i j : Linstr} {x : String}
    (h : carryScratchFreeB slotArr (A₁ ++ i :: (A₂ ++ j :: C)) = true)
    (ha : (isAccB j.li_i || isArrImmB j.li_i) = true) (hx : AccBase x j.li_i) :
    ∀ y ∈ scratchesOf i.li_i, scanExit slotArr A₂ A₂.length x ≠ some y := by
  intro y hy
  have h1 := List.all_eq_true.mp h A₁.length (List.mem_range.mpr (by simp))
  have hd : (A₁ ++ i :: (A₂ ++ j :: C)).drop (A₁.length + 1) = A₂ ++ j :: C := by simp
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, hd,
    List.all_eq_true, List.mem_range] at h1
  have h2 := h1 y hy A₂.length (by simp)
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h2
  have h3 := baseAvoidsB_base h2 ha hx
  rwa [scanExit_append_left slotArr A₂ (j :: C) A₂.length x le_rfl] at h3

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

/-- An instruction that the pass does not keep is an operation `ADCX:64` or `ADCXHI:64` with
    one destination. -/
theorem shape_of_not_kept {i : LinstrR} (h : ¬ Kept i) : ∃ d o ss, i = .Lopn [.reg d] o ss ∧
    (o = "ADCX:64" ∨ o = "ADCXHI:64") ∧ slotMov? i = none := by
  cases hs : tiedCarry? i with
  | some p =>
    have he := (tiedCarry?_eq_some.mp hs).1
    exact ⟨_, _, _, he, Or.inl rfl, by rw [he]; simp [slotMov?]⟩
  | none =>
    cases ho : carryOut? i with
    | some p =>
      have he := (carryOut?_eq_some.mp ho).1
      have hm (h : i = .Lopn [.reg p.1] "ADCXHI:64" p.2) : slotMov? i = none := by
        cases hs : slotMov? i with
        | none => rfl
        | some q => rcases slotMov?_shape hs with h' | h' <;> grind
      exact ⟨_, _, _, he, Or.inr rfl, hm he⟩
    | none => exact absurd ⟨hs, ho⟩ h

/-- The new instructions of an instruction with the destination `d` are operations with one
    destination: `d`, a register of `scratchesOf` or the new slot. -/
theorem slotCarryInstr_dst {park d o : String} {ss : List LOperand} {i r : Linstr}
    (hk : ¬ Kept i.li_i) (hi : i.li_i = .Lopn [.reg d] o ss) (h : r ∈ slotCarryInstr park i) :
    ∃ e o' ss', r.li_i = .Lopn [.reg e] o' ss' ∧
      (e = d ∨ e ∈ scratchesOf i.li_i ∨ e = park) := by
  unfold slotCarryInstr at h
  split at h
  next d' s hs =>
    obtain ⟨e, o', ss', hr, hc⟩ := carrySeg_dst h
    have hd : d' = d := by
      have he := (tiedCarry?_eq_some.mp hs).1
      grind
    refine ⟨e, o', ss', hr, ?_⟩
    simp only [scratchesOf, hs]
    grind
  next hs =>
    split at h
    next d' ss' ho =>
      have he := (carryOut?_eq_some.mp ho).1
      have hd : d' = d := by grind
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨_, _, _, rfl, Or.inr (Or.inl (by simp [scratchesOf, hs, ho]))⟩
      · exact ⟨_, _, _, rfl, Or.inl hd⟩
    next ho => exact absurd ⟨hs, ho⟩ hk

/-- The scan of an instruction that the pass does not keep passes every name other than its
    destination, and has no result at its destination. -/
theorem scan_not_kept {j : Linstr} {d o : String} {ss : List LOperand} (hk : ¬ Kept j.li_i)
    (hj : j.li_i = .Lopn [.reg d] o ss) (hd : slotArr d = none) (x : String) :
    (x = d ∧ scanExit slotArr [j] 1 x = none ∧ reloadOf slotArr [j] 1 x = none) ∨
      (x ≠ d ∧ scanExit slotArr [j] 1 x = some x) := by
  obtain ⟨d', o', ss', he, ho, hm⟩ := shape_of_not_kept hk
  have hl : faLoad? slotArr j.li_i = none := by
    by_contra hne
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
    have h' := (faLoad?_eq_some.1 hp).1
    grind
  rcases eq_or_ne x d with hx | hx
  · left
    subst hx
    simp [scanExit, reloadOf, hm, dstHitB, faLoadInto?, hl]
    simp [hj]
  · right
    rw [hj] at hm
    simp [scanExit, hm, hj, dstHitB, hd, hx, Ne.symm hx]

/-- One step of the reload scan carries the same name, or the source of a move. -/
theorem scanExit_one {j : Linstr} {x y : String} (h : scanExit slotArr [j] 1 x = some y) :
    y = x ∨ ∃ d, slotMov? j.li_i = some (d, y) := by
  simp only [scanExit, List.getElem?_cons_zero] at h
  grind

/-- **The reload scan through the pass.** Let the reload scan of `x` from the end of `A` carry
    no register of `scratchesOf` to the position after an instruction that the pass does not
    keep. Then the scan of `x` from the end of the output on `A` finds the slot that the scan
    from the end of `A` finds. -/
theorem reloadOf_slotCarry {park : String} (h15 : slotArr "R15" = none)
    (hbx : slotArr "RBX" = none) (hpark : slotArr park = none) (A : Lcmd) :
    ∀ (x : String) {q : String}, x ≠ park →
      (∀ i ∈ A, ∀ d s, slotMov? i.li_i = some (d, s) → s ≠ park) →
      (∀ i ∈ A, ¬ Kept i.li_i → ∀ d o ss, i.li_i = .Lopn [.reg d] o ss → slotArr d = none) →
      (∀ A₁ i A₂, A = A₁ ++ i :: A₂ → ∀ y ∈ scratchesOf i.li_i,
        scanExit slotArr A₂ A₂.length x ≠ some y) →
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
        (fun A₁ i A₂ hA z hz => ?_) hy'
      have h1 := hno A₁ i (A₂ ++ [j]) (by rw [hA]; simp) z hz
      rw [List.length_append, List.length_singleton, scanExit_snoc, hy] at h1
      exact h1
    have hfl : (A ++ [j]).flatMap (slotCarryInstr park) =
        A.flatMap (slotCarryInstr park) ++ slotCarryInstr park j := by simp
    rw [List.length_append, List.length_singleton, reloadOf_snoc] at h
    by_cases hk : Kept j.li_i
    · rw [hfl, slotCarryInstr_of_none hk, List.length_append, List.length_singleton,
        reloadOf_snoc]
      cases he : scanExit slotArr [j] 1 x with
      | none => rw [he] at h; exact h
      | some y => rw [he] at h; exact hmv y he h
    · obtain ⟨d, o, ss, hj, -, -⟩ := shape_of_not_kept hk
      have hd := hdst j (by simp) hk d o ss hj
      have hn : ∀ y ∈ scratchesOf j.li_i, x ≠ y := by
        intro y hy hxy
        exact hno A j [] rfl y hy (by simp [scanExit, hxy])
      have hsc := scan_not_kept hk hj hd x
      have hpass : scanExit slotArr (slotCarryInstr park j) (slotCarryInstr park j).length x =
          some x := by
        refine scanExit_pass _ fun r hr => ?_
        obtain ⟨e, o', ss', he, hc⟩ := slotCarryInstr_dst hk hj hr
        refine ⟨e, o', ss', he, ?_, ?_⟩
        · grind
        · rcases hc with rfl | hc | rfl
          · exact hd
          · rcases scratchesOf_mem hc with rfl | rfl
            · exact h15
            · exact hbx
          · exact hpark
      have hj' : scanExit slotArr [j] 1 x = some x := by grind
      rw [hj'] at h
      have h2 := reloadOf_append_scanExit slotArr (A.flatMap (slotCarryInstr park))
        (slotCarryInstr park j) (slotCarryInstr park j).length x
      rw [hpass] at h2
      rw [hfl, List.length_append, h2]
      exact hmv x hj' h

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
    array, and let the reload scan of the base of no array access carry a register of
    `scratchesOf` to the position after an earlier carry add with a slot or carry-out into a
    slot (`carryScratchFreeB`). Then the output on a body in the class is in the class. -/
theorem physImgB_slotCarryBody
    (hq : ∀ q, (slotArr q).isSome = true → hasPrefix q "qsave." = true ∨ faB q = true)
    {b : Lcmd} (hfree : carryScratchFreeB slotArr b = true) (h : physImgB slotArr b = true) :
    physImgB slotArr (slotCarryBody b) = true := by
  have h15 : slotArr "R15" = none := slotArr_none_of_prefix hq (by decide)
  have hbx : slotArr "RBX" = none := slotArr_none_of_prefix hq (by decide)
  have hpark := slotArr_parkSlot hq b
  have hdst : ∀ i ∈ b, ¬ Kept i.li_i → ∀ d o ss, i.li_i = .Lopn [.reg d] o ss →
      slotArr d = none := by
    intro i hi hk d o ss he
    obtain ⟨k, hk'⟩ := List.getElem?_of_mem hi
    have hw := (physImgB_getElem h hk').2
    obtain ⟨-, -, -, -, -, hm⟩ := shape_of_not_kept hk
    rw [he] at hw hm
    exact slotArr_of_slotWriteB hm hw
  have hmov : ∀ i ∈ b, ∀ d s, slotMov? i.li_i = some (d, s) → s ≠ parkSlot b := by
    intro i hi d s hs
    rintro rfl
    rcases slotMov?_shape hs with h' | h' <;> exact parkSlot_not_mem hi h' (by simp)
  refine physImgB_of_embed h fun k r hk => ?_
  obtain ⟨A, i, C, o, hb, rfl, hr⟩ := flatMap_getElem?_split b k r hk
  have hpos : b[A.length]? = some i := by rw [hb]; simp
  by_cases hkp : Kept i.li_i
  · have hfl : slotCarryBody b = A.flatMap (slotCarryInstr (parkSlot b)) ++
        (i :: C.flatMap (slotCarryInstr (parkSlot b))) := by
      unfold slotCarryBody
      generalize parkSlot b = park
      rw [hb, List.flatMap_append, List.flatMap_cons, slotCarryInstr_of_none hkp]
      rfl
    rw [slotCarryInstr_of_none hkp] at hr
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
          obtain ⟨-, -, -, -, -, hm⟩ := shape_of_not_kept hne
          have h1 := hR j hj
          rw [hm] at h1
          simp at h1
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
        (fun j hj => hdst j (hAb j hj)) (fun A₁ j A₂ hA => ?_) hq1]
      · exact ha
      · have hb' : b = A₁ ++ j :: (A₂ ++ i :: C) := by rw [hb, hA]; simp
        rw [hb'] at hfree
        exact carryScratchFreeB_split hfree hacc hx
  · left
    obtain ⟨d, o', ss, he, -, -⟩ := shape_of_not_kept hkp
    have hd := hdst i (by rw [hb]; simp) hkp d o' ss he
    have hrm := List.mem_of_getElem? hr
    obtain ⟨e, o₂, ss₂, hre, hc⟩ := slotCarryInstr_dst hkp he hrm
    have hen : slotArr e = none := by
      rcases hc with rfl | hc | rfl
      · exact hd
      · rcases scratchesOf_mem hc with rfl | rfl
        · exact h15
        · exact hbx
      · exact hpark
    rcases mem_slotCarryInstr (isSlot_parkSlot b) hrm with ⟨-, h0⟩ | hop
    · exact absurd h0 hkp
    · have hopn : (∃ x y, r = movOp i.li_ii x y) ∨ (∃ x y, r = adcOp i.li_ii x y) ∨
          ∃ zs, r = outOp i.li_ii zs := by
        cases hop <;> grind
      rcases hopn with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨zs, rfl⟩
      · obtain rfl : x = e := by grind [movOp]
        exact ⟨isAccB_mov (Or.inr (Or.inl rfl)), isArrImmB_mov (Or.inr (Or.inl rfl)),
          slotWriteB_of_dstOk (dstOk_single hen) _ _⟩
      · obtain rfl : x = e := by grind [adcOp]
        exact ⟨isAccB_lopn (by decide +kernel) (by decide +kernel),
          isArrImmB_of_untagCaret_ne ⟨by decide +kernel, by decide +kernel⟩ _ _,
          slotWriteB_of_dstOk (dstOk_single hen) _ _⟩
      · exact ⟨isAccB_lopn (by decide +kernel) (by decide +kernel),
          isArrImmB_of_untagCaret_ne ⟨by decide +kernel, by decide +kernel⟩ _ _,
          slotWriteB_of_dstOk (dstOk_single h15) _ _⟩

end PhysImg

/-! ## The address loads of frame arrays into registers of full width

The pass `FrameLeaWiden.widenLeas` puts a move of `0` into a register before an address load of a
frame array into it. Neither instruction is an access, and a reload scan ends at the load. -/

section Widen

variable {slotArr : String → Option (String × Nat)}

/-- **A predicate of the names** that holds on the names of the body holds on the names of the
    output of `widenLeas`. -/
theorem namesI_widenLeas {G : String → Prop} {b : Lcmd}
    (h : ∀ j ∈ b, ∀ n ∈ instrNames j.li_i, G n) :
    ∀ j ∈ widenLeas b, ∀ n ∈ instrNames j.li_i, G n := by
  intro j hj n hn
  have hm := mem_names_widenLeas hj hn
  grind

/-- An instruction of the body with the property `P` is one of the output of `widenLeas`. -/
theorem exists_mem_widenLeas {b : Lcmd} {P : Linstr → Prop} (h : ∃ i ∈ b, P i) :
    ∃ i ∈ widenLeas b, P i := by
  obtain ⟨i, hi, hp⟩ := h
  exact ⟨i, (sublist_widenLeas b).subset hi, hp⟩

/-- **No access of the output of `widenLeas` has a cell name as its base** when none of the body
    has. -/
theorem cellBaseFreeB_widenLeas {b : Lcmd} (h : cellBaseFreeB b = true) :
    cellBaseFreeB (widenLeas b) = true := by
  unfold cellBaseFreeB at h ⊢
  rw [List.all_eq_true] at h ⊢
  refine forall_widenLeas h fun i _ d _ _ => ?_
  simp [zeroOp]

/-- The scan of a concatenation. -/
theorem widenAt_append (tab : Array (List String)) (A C : Lcmd) (k : Nat) :
    widenAt tab (A ++ C) k = widenAt tab A k ++ widenAt tab C (k + A.length) := by
  simp [widenAt, List.zipIdx_append]

/-- An instruction of the scan lies in the segment of an instruction of the body. -/
theorem widenAt_getElem?_split {tab : Array (List String)} {b : Lcmd} {k m : Nat} {r : Linstr}
    (h : (widenAt tab b k)[m]? = some r) : ∃ A i C o, b = A ++ i :: C ∧
      m = (widenAt tab A k).length + o ∧
      (widenLea (tab.getD (k + A.length) []) i)[o]? = some r := by
  induction b generalizing k m with
  | nil => simp [widenAt] at h
  | cons i b ih =>
    have h1 : (widenLea (tab.getD k []) i ++ widenAt tab b (k + 1))[m]? = some r := by
      simpa [widenAt_cons] using h
    by_cases hm : m < (widenLea (tab.getD k []) i).length
    · refine ⟨[], i, b, m, ?_, ?_, ?_⟩
      · simp
      · simp [widenAt]
      · grind
    · have h2 : (widenAt tab b (k + 1))[m - (widenLea (tab.getD k []) i).length]? = some r := by
        grind
      obtain ⟨A, i', C, o, hb, hm', hr⟩ := ih h2
      refine ⟨i :: A, i', C, o, ?_, ?_, ?_⟩
      · simp [hb]
      · grind [widenAt_cons]
      · grind

/-- The reload scan at the end of a segment of the scan. -/
theorem reloadOf_append_widenLea {A B : Lcmd} {j : Linstr} (W : List String)
    (h : ∀ y, reloadOf slotArr B B.length y = reloadOf slotArr A A.length y)
    (hd : ∀ d, faLeaDst? j.li_i = some d → slotArr d = none) (x : String) :
    reloadOf slotArr (B ++ widenLea W j) (B ++ widenLea W j).length x =
      reloadOf slotArr (A ++ [j]) (A ++ [j]).length x := by
  have e1 := reloadOf_append_scanExit slotArr A [j] 1 x
  have e2 := reloadOf_append_scanExit slotArr B (widenLea W j) (widenLea W j).length x
  simp only [List.length_append, List.length_singleton]
  rw [e1, e2]
  cases hds : faLeaDst? j.li_i with
  | none => simp [widenLea, hds, h]
  | some d =>
    obtain ⟨q, he, -⟩ := faLeaDst?_eq_some.mp hds
    have hn := hd d hds
    by_cases hw : W.contains d = true
    · have hz : widenLea W j = [zeroOp j.li_ii d, j] := by simp only [widenLea, hds, hw, ite_true]
      rw [hz]
      by_cases hx : d = x
      · simp [scanExit, reloadOf, slotMov?, zeroOp, dstHitB, he, hx]
      · simp [scanExit, slotMov?, zeroOp, dstHitB, he, hn, hx, h]
    · have hz : widenLea W j = [j] := by simp only [widenLea, hds, hw]; rfl
      simp [hz, h]

/-- **The reload scan through the scan of the pass** finds the slot that it finds in the body,
    when no address load of a frame array writes an array slot. -/
theorem reloadOf_widenAt (tab : Array (List String)) (k : Nat) {A : Lcmd}
    (hd : ∀ i ∈ A, ∀ d, faLeaDst? i.li_i = some d → slotArr d = none) (x : String) :
    reloadOf slotArr (widenAt tab A k) (widenAt tab A k).length x =
      reloadOf slotArr A A.length x := by
  induction A using List.reverseRecOn generalizing x with
  | nil => simp [widenAt]
  | append_singleton A j ih =>
    have ih' := ih fun i hi => hd i (by simp [hi])
    have hs : widenAt tab (A ++ [j]) k =
        widenAt tab A k ++ widenLea (tab.getD (k + A.length) []) j := by
      rw [widenAt_append, widenAt_cons]
      simp [widenAt]
    rw [hs]
    exact reloadOf_append_widenLea _ ih' (hd j (by simp)) x

/-- An address load of a frame array in a body of the image class writes no array slot. -/
theorem slotArr_of_faLeaDst {b : Lcmd} (h : physImgB slotArr b = true) {i : Linstr}
    (hi : i ∈ b) {d : String} (hd : faLeaDst? i.li_i = some d) : slotArr d = none := by
  obtain ⟨q, he, -⟩ := faLeaDst?_eq_some.mp hd
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
  have hw := (physImgB_getElem h hk).2
  rw [he] at hw
  exact slotArr_of_slotWriteB (by simp [slotMov?]) hw

/-- An instruction with a destination that is no array slot and a mnemonic of no access meets
    the first case of `physImgB_of_embed`. -/
theorem noAcc_widen {d : String} (hd : slotArr d = none) (c : Lcmd) (k : Nat) {o : String}
    (ho : o = "MOV:64" ∨ o = "LEA:64") (ss : List LOperand) :
    isAccB (.Lopn [.reg d] o ss) = false ∧ isArrImmB (.Lopn [.reg d] o ss) = false ∧
      slotWriteB slotArr c k (.Lopn [.reg d] o ss) = true := by
  refine ⟨?_, ?_, slotWriteB_of_dstOk (dstOk_single hd) _ _⟩
  · rcases ho with rfl | rfl <;> exact isAccB_lopn (by decide +kernel) (by decide +kernel)
  · rcases ho with rfl | rfl <;>
      exact isArrImmB_of_untagCaret_ne ⟨by decide +kernel, by decide +kernel⟩ _ _

/-- **The pass `widenLeas` keeps the image class.** -/
theorem physImgB_widenLeas {b : Lcmd} (h : physImgB slotArr b = true) :
    physImgB slotArr (widenLeas b) = true := by
  refine widenLeas_cases (P := fun c => physImgB slotArr c = true) h fun tab => ?_
  refine physImgB_of_embed h fun k r hk => ?_
  obtain ⟨A, i, C, o, hb, rfl, hr⟩ := widenAt_getElem?_split hk
  have hib : i ∈ b := by simp [hb]
  cases hds : faLeaDst? i.li_i with
  | some d =>
    have hd := slotArr_of_faLeaDst h hib hds
    obtain ⟨q, he, -⟩ := faLeaDst?_eq_some.mp hds
    have hrm : r = zeroOp i.li_ii d ∨ r = i := by
      have hm := List.mem_of_getElem? hr
      grind [widenLea]
    left
    rcases hrm with rfl | rfl
    · exact noAcc_widen hd _ _ (.inl rfl) _
    · rw [he]
      exact noAcc_widen hd _ _ (.inr rfl) _
  | none =>
    have hw : widenLea (tab.getD (0 + A.length) []) i = [i] := by simp [widenLea, hds]
    have hor : o = 0 ∧ r = i := by
      cases o <;> simp_all
    have hs : widenAt tab b 0 = widenAt tab A 0 ++ (i :: widenAt tab C (0 + A.length + 1)) := by
      simp [hb, widenAt_append, widenAt_cons, widenLea, hds]
    obtain ⟨rfl, rfl⟩ := hor
    refine .inr ⟨A.length, by simp [hb], fun x _ hx => ?_, .inl fun R hR => ?_⟩
    · rw [hb, accArr_append_left _ _ _ _ _ le_rfl] at hx
      rw [hs, show (widenAt tab A 0).length + 0 = (widenAt tab A 0).length from rfl,
        accArr_append_left _ _ _ _ _ le_rfl]
      have hre := reloadOf_widenAt (slotArr := slotArr) tab 0 (A := A)
        (fun j hj d hd => slotArr_of_faLeaDst h (by simp [hb, hj]) hd) x
      simpa [accArr, hre] using hx
    · unfold entryRegB at hR ⊢
      rw [hb, List.take_left' rfl, List.all_eq_true] at hR
      rw [hs, show (widenAt tab A 0).length + 0 = (widenAt tab A 0).length from rfl,
        List.take_left' rfl, List.all_eq_true]
      intro j hj
      rcases mem_widenAt hj with hj | ⟨i', hi', d, hd', -⟩
      · exact hR j hj
      · obtain ⟨q, he, -⟩ := faLeaDst?_eq_some.mp hd'
        have h1 := hR i' hi'
        simp [he, slotMov?] at h1

end Widen

end CatCrypt.Crypto.SecureCompilation.Haxc.SlotCarryFacts
