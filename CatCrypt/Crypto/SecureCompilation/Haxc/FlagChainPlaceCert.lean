/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace

/-!
# The certificate of definite assignment of the carry chains

## Main results

* `noName_placeChain_of_dropped`: the name of a removed carry-out binding that is not kept
  occurs nowhere in the output.
* `forall₂_placeSegsN`, `PlaceSeg.use`, `PlaceSeg.def_last`: the reads and the writes of a
  segment.
* `Cert.placeChain`: `placeChain` keeps a certificate of definite assignment.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (opNames)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInit (Cert)

variable {keep : List String} {code : List LinstrRM}

/-! ## 1. The names of the removed bindings -/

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

/-! ## 2. The certificate of definite assignment -/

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

/-! ## 3. The certificate of definite assignment -/

/-- **`placeChain` keeps a certificate of definite assignment**: a name a segment reads is read
    by its instruction or written directly before, and the last instruction of a segment writes
    the names its instruction writes, unless the name occurs nowhere in the output. -/
theorem Cert.placeChain {E : String → Prop} {D : Nat → String → Prop} (hC : Cert E code D)
    (keep : List String) : ∃ D', Cert E (FlagChainPlace.placeChain keep code) D' := by
  have hS := segSpec_placeChain keep code
  have hV := segView_flatten (forall₂_placeSegsN keep code)
  refine ⟨_, Cert.of_segSpec hC hS (fun r => NoName r (FlagChainPlace.placeChain keep code)) ?_ ?_⟩
  · intro x y i hx hi r hr
    obtain ⟨i', s, t, hi', hR, hst, htx, hpre, -⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    have hn : ¬ NoName r (FlagChainPlace.placeChain keep code) := by
      grind [NoName, mem_instrNames_of_use_or_def]
    obtain h | ⟨t0, y', ht, hy', hl, hd⟩ := hR.1.use hst hr
    · grind
    · have hp : (FlagChainPlace.placeChain keep code)[x - 1]? = some y' := by
        have h0 := hpre t0 (by grind)
        rw [show x - t + t0 = x - 1 by omega] at h0
        exact h0.trans hy'
      grind [writtenBlk_prev]
  · intro x y i hx hi hy hl r hr
    obtain ⟨i', s, t, hi', hR, hst, htx, hpre, hlast⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    have ht : t + 1 = s.length := hlast hl
    obtain h | ⟨ss, hi2, hk⟩ := hR.1.def_last hst ht hr
    · grind
    · have h3 := hR.2 r ss hi2
      grind

end CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
