/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
public import CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafLink

/-!
# The record of a leaf kernel on arrays of words

A leaf kernel on arrays of `n` words takes a pointer in each argument register and stores its
result in the `n` words at the register `po`. This module gives its record `Hax.LinkedFn`
(`leafRecord`), the callee signature the record states (`recordSig`), and the facts on the frame
and the memory that its callee specification needs.

## Main definitions and results

* `LeafSep`: the pointer regions of a layout lie outside the bytes below the stack register.
* `LeafSep.winSep`: `LeafSep` separates the out window of the result from the frame.
* `runBlockA_framePrologue`, `runBlockA_framed_mem`, `wordsAt_framePrologue`: the red-zone
  prologue and epilogue over address memory.
* `decode_eq_of_tags`: a decoded program from the tags of its instructions.
* `leafRecord`, `recordSig`: the record and the callee signature it states.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafRecord

open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.LeafFrame
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafLink
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Haxc (AbiLayout AbiArg ArgKind wordsAt)
open CatCrypt.Crypto.Hax (LinkedFn)
open CatCrypt.Crypto.Hax.ImpToNF (dec dec_arr_word)
open _root_.Hax (Value)
open _root_.Hax.FieldTag (limbsOf limbsDec length_limbsOf limbsOf_word)

/-! ## Pointer regions outside the frame -/

/-- The words of every pointer region of `σ`, those of the inputs included, lie outside the
    `G` bytes below `%rsp`. -/
def LeafSep (σ : AbiLayout) (G : Nat) (s : AState) : Prop :=
  ∀ p ∈ σ.regions, ∀ j < p.2, ∀ x, InRange8 (s.regs p.1 + BitVec.ofNat 64 (8 * j)) x →
    ¬ InFrame (s.regs "%rsp") G x

/-- Regions outside `G` bytes below `%rsp` lie outside `F ≤ G` bytes. -/
theorem LeafSep.mono {σ : AbiLayout} {F G : Nat} {s : AState} (h : LeafSep σ G s)
    (hFG : F ≤ G) : LeafSep σ F s :=
  fun p hp j hj x hx hf => h p hp j hj x hx (inFrame_of_le hFG hf)

/-- A byte of the window of `n` words from `a` lies in one of the words. -/
theorem exists_inRange8_of_inWin {a x : BitVec 64} {n : Nat} (h : InWin a 0 (8 * n) x) :
    ∃ j < n, InRange8 (a + BitVec.ofNat 64 (8 * j)) x := by
  have h' : (x - a).toNat < 8 * n := by
    have h0 : BitVec.ofInt 64 0 = 0 := by decide
    unfold InWin at h
    grind
  refine ⟨(x - a).toNat / 8, by omega, ?_⟩
  unfold InRange8
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The out window of the result is separated from the frame when the result region is a
    pointer region of the layout. -/
theorem LeafSep.winSep {σ : AbiLayout} {G red n : Nat} {po : String} {s : AState}
    (h : LeafSep σ G s) (hr : (po, n) ∈ σ.regions) :
    WinSep ⟨red, [(po, 0, 8 * n)]⟩ G s.regs := by
  intro w hw x hx
  obtain rfl := List.mem_singleton.1 hw
  obtain ⟨j, hj, hj'⟩ := exists_inRange8_of_inWin hx
  exact h _ hr j hj x hj'

/-! ## The red-zone frame over address memory -/

theorem read64_congr_inRange (m m' : AMem) (a : BitVec 64)
    (h : ∀ x, InRange8 a x → m' x = m x) : read64 m' a = read64 m a := by
  grind [read64, InRange8]

/-- The bytes of a red-zone slot lie in the frame of `48` bytes. -/
theorem slot_inFrame (sp x : BitVec 64) {o : Int}
    (ho : o ∈ [(-8 : Int), -16, -24, -32, -40, -48]) (h : InRange8 (sp + BitVec.ofInt 64 o) x) :
    InFrame sp 48 x := by
  grind [InRange8, InFrame]

/-- **Stores at offsets of `%rsp`** keep the registers and the flags, and every byte outside
    the stored words. -/
theorem runBlockA_rspStores (L : List (Int × String)) (s : AState) :
    (runBlockA s (L.map fun p => .storeMem "%rsp" p.1 (.reg p.2))).regs = s.regs ∧
      (runBlockA s (L.map fun p => .storeMem "%rsp" p.1 (.reg p.2))).flags = s.flags ∧
      ∀ x, (∀ p ∈ L, ¬ InRange8 (s.regs "%rsp" + BitVec.ofInt 64 p.1) x) →
        (runBlockA s (L.map fun p => .storeMem "%rsp" p.1 (.reg p.2))).mem x = s.mem x := by
  induction L generalizing s with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons p L ih =>
    obtain ⟨h1, h2, h3⟩ := ih (evalInstrA s (.storeMem "%rsp" p.1 (.reg p.2)))
    refine ⟨h1, h2, fun x hx => ?_⟩
    change (runBlockA (evalInstrA s (.storeMem "%rsp" p.1 (.reg p.2)))
      (L.map fun p => .storeMem "%rsp" p.1 (.reg p.2))).mem x = s.mem x
    rw [h3 x fun q hq => hx q (List.mem_cons_of_mem _ hq)]
    exact write64_of_not_inRange _ _ _ _ (hx p List.mem_cons_self)

/-- **Loads from offsets of `%rsp`** keep the memory. -/
theorem runBlockA_rspLoads_mem (L : List (String × Int)) (s : AState) :
    (runBlockA s (L.map fun p => .loadMem p.1 "%rsp" p.2)).mem = s.mem := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih => grind [runBlockA_cons, evalInstrA, writeAddr]

/-- **The red-zone prologue over address memory** keeps the registers and the flags, and
    every byte outside the `48` bytes below `%rsp`. -/
theorem runBlockA_framePrologue (s : AState) :
    (runBlockA s framePrologue).regs = s.regs ∧ (runBlockA s framePrologue).flags = s.flags ∧
      ∀ x, ¬ InFrame (s.regs "%rsp") 48 x → (runBlockA s framePrologue).mem x = s.mem x := by
  obtain ⟨h1, h2, h3⟩ := runBlockA_rspStores
    [(-8, "%rbx"), (-16, "%rbp"), (-24, "%r12"), (-32, "%r13"), (-40, "%r14"), (-48, "%r15")] s
  refine ⟨h1, h2, fun x hx => h3 x fun p hp hr => hx (slot_inFrame _ _ ?_ hr)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The framed block over address memory** ends with the memory of the body run after
    the prologue. -/
theorem runBlockA_framed_mem (s : AState) (body : List (JInstr 64)) :
    (runBlockA s (framePrologue ++ body ++ frameEpilogue)).mem =
      (runBlockA (runBlockA s framePrologue) body).mem := by
  rw [runBlockA_append, runBlockA_append]
  exact runBlockA_rspLoads_mem
    [("%rbx", -8), ("%rbp", -16), ("%r12", -24), ("%r13", -32), ("%r14", -40), ("%r15", -48)] _
/-- The words at an address whose bytes keep their values read the same. -/
theorem wordsAt_congr {m m' : AMem} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, ∀ x, InRange8 (a + BitVec.ofNat 64 (8 * j)) x → m' x = m x) :
    wordsAt m' a n = wordsAt m a n := by
  unfold wordsAt
  refine List.map_congr_left fun j hj => ?_
  rw [read64_congr_inRange m m' _ (h j (List.mem_range.1 hj))]

/-- **The prologue keeps the words of every pointer region** outside the `48` bytes below
    `%rsp`. -/
theorem wordsAt_framePrologue {σ : AbiLayout} {G n : Nat} {r : String} {s : AState}
    (h : LeafSep σ G s) (hG : 48 ≤ G) (hr : (r, n) ∈ σ.regions) :
    wordsAt (runBlockA s framePrologue).mem (s.regs r) n = wordsAt s.mem (s.regs r) n :=
  wordsAt_congr fun j hj x hx =>
    (runBlockA_framePrologue s).2.2 x (h.mono hG _ hr j hj x hx)

/-! ## The decoded code from its tags -/

/-- The tag of a decoded instruction: the instruction of an `op`, `none` for `ret`, and no
    tag for the other instructions. -/
def rTag : RInstr → Option (Option (JInstr 64))
  | .op i => some (some i)
  | .ret => some none
  | _ => none

/-- A program whose tags are the tags of a block followed by `ret` is that block followed by
    `ret`. -/
theorem eq_of_rTag :
    ∀ (L : List (JInstr 64)) (q : List RInstr),
      q.map rTag = L.map (fun i => some (some i)) ++ [some none] →
        q = L.map RInstr.op ++ [RInstr.ret] := by
  intro L
  induction L with
  | nil =>
    intro q h
    cases q with
    | nil => simp at h
    | cons r q' =>
      cases q' with
      | cons _ _ => simp at h
      | nil =>
        simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq, and_true] at h
        cases r <;> simp_all [rTag]
  | cons i L ih =>
    intro q h
    cases q with
    | nil => simp at h
    | cons r q' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [ih q' h2]
      cases r <;> simp_all [rTag]

/-- **The decoded program from its tags.** -/
theorem decode_eq_of_tags {bs : List (BitVec 8)}
    {L : List (JInstr 64)}
    (h : (decodeLprog bs).map (·.map rTag) =
      some (L.map (fun i => some (some i)) ++ [some none])) :
    decodeLprog bs = some (L.map RInstr.op ++ [RInstr.ret]) := by
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h
  rw [hq, eq_of_rTag L q he]

/-! ## The record of a leaf kernel -/

/-- **The layout of a leaf kernel**: the parameters `ps`, each an array of `n` words at the
    register of its second component, the result the `n` words at the entry value of `po`, and
    the stack words at the offsets `-G` to `-8` of `%rsp`. -/
def leafLayout (ps : List (String × String)) (po : String) (n G : Nat) : AbiLayout :=
  AbiLayout.mk (ps.map fun p => ⟨p.1, p.2, .words n⟩) [] (.words po n) [] (-(G : Int)) (-8) [] []

/-- The register of a parameter is the pointer of a region of `n` words. -/
theorem mem_leafLayout_regions {ps : List (String × String)} {po r : String} {n G : Nat}
    (h : r ∈ ps.map (·.2)) : (r, n) ∈ (leafLayout ps po n G).regions := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  simp only [AbiLayout.regions, leafLayout, List.mem_filterMap, List.mem_map]
  exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩

/-- The public data of a leaf kernel: `%rsp` and the registers of the parameters. -/
def leafPub (ps : List (String × String)) : PubA := ⟨"%rsp" :: ps.map (·.2), [], false, []⟩

/-- The limbs of a number in `n` words decode as an array of `n` words. -/
theorem dec_limbsOf_isSome (n a : Nat) :
    (dec (.arr n (.word 64)) (.array (limbsOf n a))).isSome = true := by
  obtain ⟨f, hf, -⟩ := dec_arr_word _ (limbsOf_word n a) (length_limbsOf n a)
  simp [hf]

/-- **The record of a leaf kernel** on arrays of `n` words, with the symbol `name`, the
    parameters at the registers of `ps`, the result at the register `po`, the meaning `sem` and
    the code `bytes`. Its precondition is that the parameter arrays lie outside the `G` bytes
    below `%rsp` (`LeafSep`) and that the meaning is defined at the arguments; it may write those
    `G` bytes and the `n` words at `po`; its postcondition is that the read-back of the result
    is the value of the meaning; two entry states are publicly related when they agree on `%rsp`
    and on the registers of the parameters; it may change the registers `clob`. Its store policy
    is a red zone of `red` bytes and the out window of the result. -/
def leafRecord (name : String) (ps : List (String × String)) (po : String) (n G red : Nat)
    (clob : List String) (sem : List Value → Option Value)
    (sem_res : ∀ vals v, sem vals = some v → (dec (.arr n (.word 64)) v).isSome = true)
    (bytes : List (BitVec 8)) : LinkedFn where
  name := name
  params := ps.map fun p => (p.1, .arr n (.word 64))
  res := .arr n (.word 64)
  sem := sem
  sem_res := sem_res
  layout := leafLayout ps po n G
  pre s := LeafSep (leafLayout ps po n G) G s ∧
    (sem ((leafLayout ps po n G).args.map (·.read s))).isSome = true
  foot s := KeepFoot ⟨0, [(po, 0, 8 * n)]⟩ G s.regs
  post s s' := ∀ v, sem ((leafLayout ps po n G).args.map (·.read s)) = some v →
    (leafLayout ps po n G).ResultOf s s' v
  pub s₁ s₂ := (leafPub ps).Agree s₁ s₂
  pub_of_regs s₁ s₂ hsp hregs := by
    refine ⟨fun x hx => ?_, fun _ ho => absurd ho List.not_mem_nil,
      fun h => absurd h Bool.false_ne_true, fun _ hq => absurd hq List.not_mem_nil⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hsp
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact hregs ⟨p.1, p.2, .words n⟩
        (List.mem_map_of_mem (f := fun p : String × String => (⟨p.1, p.2, .words n⟩ : AbiArg))
          hp) rfl
  post_sem _ _ _ _ h hv := h _ hv
  clob := clob
  frame := G
  bytes := bytes
  pol := ⟨red, [(po, 0, 8 * n)]⟩

/-- The callee interface of a linked function: its clobber set, precondition, footprint,
    postcondition and public relation, without named arguments or word result. -/
def recordSig (l : LinkedFn) : CalleeSig :=
  ⟨[], none, fun x => l.clob.contains x, l.pre, l.foot, l.post, l.pub⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafRecord
