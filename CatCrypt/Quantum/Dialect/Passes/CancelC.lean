/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Traits
public import CatCrypt.Quantum.Dialect.Cancel
public import CatCrypt.Quantum.Dialect.Passes.Basic

/-!
# Commutation-aware cancellation along def-use

Cancellation of a self-inverse operation against its user on the value level, generic in the
operation alphabet through `OpSig` and `OpTraits`. Unlike `cancel`, the walk from an
operation to its user also passes operations that read a tracked value at a commuting kind
(diagonal with diagonal, X-like with X-like): the tracked values then move to the results of
that operation. Pinned operations, which act on a resource named by an attribute, block the
walk. The pass enters the arms of a conditional and the bodies of loops. Inside a region it
carries the set of values that leave the region (the join sources of an arm; the bit, the exit
fields and every value the body or the continuation reads, for a guard; the yield fields of a
body) and does not cancel a pair whose tracked values meet that set; at the top level the set is
empty.

## Main definitions

* `commK`: two commutation kinds at one value commute.
* `passes`: an operation lets the tracked values of given kinds pass.
* `dropUserC`: the program without the user of the tracked values, across passing operations,
  refusing a user whose tracked values escape.
* `cancelCKeep`: the cancellation pass in a region with escaping values `esc`, in which the
  operations that `keep` marks start no cancellation.
* `cancelCE`: `cancelCKeep` with no marked operation.
* `cancelC`: the cancellation pass at the top level.

## Main results

* `resGo_cancelCKeep`, `resGo_cancelC`: no component of the cost rises.
* `peakGo_cancelCKeep`, `peakGo_cancelC`: the peak of live qubit values does not rise.
* `cancelC_res_le_of`, `cancelC_res_le`: the components of a program do not rise.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.Optimization.CommuteCancel (Kind)

namespace CatCrypt.Quantum.Dialect

/-- Two kinds at one value commute. -/
def commK : Kind → Kind → Bool
  | .diag, .diag => true
  | .xl, .xl => true
  | _, _ => false

/-- The operation `g` with qubit operands `qi` lets the tracked values `cur` of kinds `ks`
    pass: it is not pinned, its qubit results are its qubit operands, and at every tracked
    operand its kind commutes with the tracked kind. -/
def passes {O : Type} [OpTraits O] (ks : List Kind) (cur : List ℕ) (g : O) (qi : List ℕ) :
    Bool :=
  !OpTraits.pinned g && OpTraits.thru g && (OpTraits.kinds g).length == qi.length &&
    (qi.zip (OpTraits.kinds g)).all fun x =>
      match (cur.zip ks).lookup x.1 with
      | some ko => commK ko x.2
      | none => true

/-- The program without the user of the tracked values `cur`, provided that they do not meet the
    escaping values `esc` of the enclosing region. An operation on other values is skipped. An
    operation that reads tracked values at commuting kinds is kept, with those operands replaced
    by values of `back` and the tracking moved to its results. -/
def dropUserC {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] (o : O) (ks : List Kind)
    (esc : List ℕ) : List ℕ → List ℕ → Prog O → Option (Prog O)
  | cur, back, .op o' ins outs k =>
      if o' = o ∧ ins = cur ∧ (outs ++ cur).all (· ∉ esc) then
        some (substV (ren (outs ++ cur) (back ++ back)) k)
      else if ins.all (· ∉ cur) then (dropUserC o ks esc cur back k).map (.op o' ins outs ·)
      else
        let qi := ofTy .qubit (OpSig.ins o') ins
        let qo := ofTy .qubit (OpSig.outs o') outs
        if passes ks cur o' qi ∧ qi.length = qo.length then
          (dropUserC o ks esc (cur.map (ren qi qo))
            ((cur.zip back).map fun x => if x.1 ∈ qi then ren qi qo x.1 else x.2) k).map
            (.op o' (ins.map (ren cur back)) outs ·)
        else none
  | _, _, _ => none

/-- Commutation-aware cancellation with marked operations, in every region. The list `esc`
    holds the values that leave the current region: the join sources of an arm; the bit, the exit
    fields and the values the body and the continuation read, for a guard; the yield fields of a
    body. An operation that `keep` marks starts no cancellation; it may still be removed as the
    user of an earlier operation. -/
def cancelCKeep {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (keep : O → List ℕ → List ℕ → Bool) : List ℕ → Prog O → Prog O
  | _, .done => .done
  | esc, .op o ins outs k =>
      if OpTraits.selfInv o && !keep o ins outs then
        match dropUserC o (OpTraits.kinds o) esc outs ins (cancelCKeep keep esc k) with
        | some k' => k'
        | none => .op o ins outs (cancelCKeep keep esc k)
      else .op o ins outs (cancelCKeep keep esc k)
  | esc, .ifBit b t e js k =>
      .ifBit b (cancelCKeep keep (js.map Join.thn) t) (cancelCKeep keep (js.map Join.els) e) js
        (cancelCKeep keep esc k)
  | esc, .whileBit g b body cs k =>
      .whileBit (cancelCKeep keep (b :: (cs.map Carry.exit ++ Prog.reads body ++ Prog.reads k)) g)
        b (cancelCKeep keep (cs.map Carry.yld) body) cs (cancelCKeep keep esc k)

/-- Cancellation of self-inverse operations across commuting users, in every region:
    `cancelCKeep` with no marked operation. -/
def cancelCE {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] (esc : List ℕ) (p : Prog O) :
    Prog O :=
  cancelCKeep (fun _ _ _ => false) esc p

/-- Cancellation of self-inverse operations across commuting users, at the top level. -/
def cancelC {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] (p : Prog O) : Prog O :=
  cancelCE [] p

/-- Dropping the user across commuting operations raises no component. -/
theorem resGo_dropUserC {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] (cost : O → Res)
    {o : O} {ks : List Kind} {esc : List ℕ} (q : Prog O) :
    ∀ {cur back : List ℕ} {k' : Prog O}, dropUserC o ks esc cur back q = some k' →
      Prog.resGo cost k' ≤ Prog.resGo cost q := by
  induction q with
  | done => intro cur back k' h; simp [dropUserC] at h
  | op o' ins outs k ih =>
    intro cur back k' h
    simp only [dropUserC] at h
    split_ifs at h with h1 h2 h3
    · cases h
      rw [Prog.resGo_substV]
      exact Res.right_le_add (cost o') (Prog.resGo cost k)
    · obtain ⟨k'', hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Res.add_le_add le_rfl (ih hk)
    · obtain ⟨k'', hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Res.add_le_add le_rfl (ih hk)
  | ifBit b t e js k iht ihe ihk => intro cur back k' h; simp [dropUserC] at h
  | whileBit g b body cs k ihg ihb ihk => intro cur back k' h; simp [dropUserC] at h

/-- Dropping the user across commuting operations, for an operation with as many qubit operands
    as qubit results, does not raise the peak of live qubit values. -/
theorem peakGo_dropUserC {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] {o : O}
    {ks : List Kind} {esc : List ℕ} (hq : nQ (OpSig.ins o) = nQ (OpSig.outs o)) (q : Prog O) :
    ∀ {cur back : List ℕ} {k' : Prog O} {c : ℕ}, dropUserC o ks esc cur back q = some k' →
      peakGo c k' ≤ peakGo c q := by
  induction q with
  | done => intro cur back k' c h; simp [dropUserC] at h
  | op o' ins outs k ih =>
    intro cur back k' c h
    simp only [dropUserC] at h
    split_ifs at h with h1 h2 h3
    · cases h
      obtain ⟨rfl, -, -⟩ := h1
      have := Prog.peakGo_mono k (c := c) (d := c - nQ (OpSig.ins o') + nQ (OpSig.outs o'))
        (by omega)
      simp only [Prog.peakGo_substV, peakGo]
      omega
    · obtain ⟨k'', hk, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih (c := c - nQ (OpSig.ins o') + nQ (OpSig.outs o')) hk
      simp only [peakGo]
      omega
    · obtain ⟨k'', hk, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih (c := c - nQ (OpSig.ins o') + nQ (OpSig.outs o')) hk
      simp only [peakGo]
      omega
  | ifBit b t e js k iht ihe ihk => intro cur back k' c h; simp [dropUserC] at h
  | whileBit g b body cs k ihg ihb ihk => intro cur back k' c h; simp [dropUserC] at h

/-- Cancellation with marked operations raises no component of the cost. -/
theorem resGo_cancelCKeep {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] (cost : O → Res)
    (keep : O → List ℕ → List ℕ → Bool) (p : Prog O) :
    ∀ esc, Prog.resGo cost (cancelCKeep keep esc p) ≤ Prog.resGo cost p := by
  induction p with
  | done => intro esc; exact le_rfl
  | op o ins outs k ih =>
    intro esc
    have hk : Prog.resGo cost (.op o ins outs (cancelCKeep keep esc k)) ≤
        Prog.resGo cost (.op o ins outs k) :=
      Res.add_le_add le_rfl (ih esc)
    by_cases hinv : (OpTraits.selfInv o && !keep o ins outs) = true
    · cases hdr : dropUserC o (OpTraits.kinds o) esc outs ins (cancelCKeep keep esc k) with
      | none => simpa [cancelCKeep, hinv, hdr] using hk
      | some k' =>
        have h1 := resGo_dropUserC cost (cancelCKeep keep esc k) hdr
        simp only [cancelCKeep, hinv, hdr, ↓reduceIte]
        have h2 : Prog.resGo cost k ≤ Prog.resGo cost (.op o ins outs k) :=
          Res.right_le_add (cost o) (Prog.resGo cost k)
        exact h1.trans ((ih esc).trans h2)
    · simpa [cancelCKeep, hinv] using hk
  | ifBit b t e js k iht ihe ihk =>
    intro esc
    simp only [cancelCKeep, Prog.resGo]
    exact Res.add_le_add (Res.sup_le_sup (iht _) (ihe _)) (ihk esc)
  | whileBit g b body cs k ihg ihb ihk =>
    intro esc
    simp only [cancelCKeep, Prog.resGo]
    exact Res.add_le_add (Res.add_le_add (ihg _) (ihb _)) (ihk esc)

/-- Cancellation in a region raises no component other than the width. -/
theorem resGo_cancelCE {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] (cost : O → Res)
    (p : Prog O) : ∀ esc, Prog.resGo cost (cancelCE esc p) ≤ Prog.resGo cost p :=
  resGo_cancelCKeep cost _ p

/-- Cancellation across commuting users raises no component other than the width. -/
theorem resGo_cancelC {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] (cost : O → Res)
    (p : Prog O) : Prog.resGo cost (cancelC p) ≤ Prog.resGo cost p :=
  resGo_cancelCE cost p []

/-- Cancellation with marked operations does not raise the peak of live qubit values, when a
    self-inverse operation has as many qubit operands as qubit results. -/
theorem peakGo_cancelCKeep {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (hinv : ∀ o : O, OpTraits.selfInv o = true → nQ (OpSig.ins o) = nQ (OpSig.outs o))
    (keep : O → List ℕ → List ℕ → Bool) (p : Prog O) :
    ∀ (esc : List ℕ) (c : ℕ), peakGo c (cancelCKeep keep esc p) ≤ peakGo c p := by
  induction p with
  | done => intro esc c; exact le_rfl
  | op o ins outs k ih =>
    intro esc c
    have hk := ih esc (c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
    by_cases hi : (OpTraits.selfInv o && !keep o ins outs) = true
    · have hs : OpTraits.selfInv o = true := (Bool.and_eq_true _ _).mp hi |>.1
      cases hdr : dropUserC o (OpTraits.kinds o) esc outs ins (cancelCKeep keep esc k) with
      | none => simp only [cancelCKeep, hi, hdr, ↓reduceIte, peakGo]; omega
      | some k' =>
        have h1 := peakGo_dropUserC (c := c) (hinv o hs) (cancelCKeep keep esc k) hdr
        have h2 := Prog.peakGo_mono (cancelCKeep keep esc k) (c := c)
          (d := c - nQ (OpSig.ins o) + nQ (OpSig.outs o)) (by have := hinv o hs; omega)
        simp only [cancelCKeep, hi, hdr, ↓reduceIte, peakGo]
        omega
    · simp only [cancelCKeep, hi, Bool.false_eq_true, ↓reduceIte, peakGo]
      omega
  | ifBit b t e js k iht ihe ihk =>
    intro esc c
    have := iht (js.map Join.thn) c
    have := ihe (js.map Join.els) c
    have := ihk esc c
    simp only [cancelCKeep, peakGo]
    omega
  | whileBit g b body cs k ihg ihb ihk =>
    intro esc c
    have := ihg (b :: (cs.map Carry.exit ++ Prog.reads body ++ Prog.reads k)) c
    have := ihb (cs.map Carry.yld) c
    have := ihk esc c
    simp only [cancelCKeep, peakGo]
    omega

/-- Cancellation in a region does not raise the peak of live qubit values, when a self-inverse
    operation has as many qubit operands as qubit results. -/
theorem peakGo_cancelCE {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (hinv : ∀ o : O, OpTraits.selfInv o = true → nQ (OpSig.ins o) = nQ (OpSig.outs o))
    (p : Prog O) : ∀ (esc : List ℕ) (c : ℕ), peakGo c (cancelCE esc p) ≤ peakGo c p :=
  peakGo_cancelCKeep hinv _ p

/-- Cancellation across commuting users does not raise the peak of live qubit values, when a
    self-inverse operation has as many qubit operands as qubit results. -/
theorem peakGo_cancelC {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (hinv : ∀ o : O, OpTraits.selfInv o = true → nQ (OpSig.ins o) = nQ (OpSig.outs o))
    (p : Prog O) (c : ℕ) : peakGo c (cancelC p) ≤ peakGo c p :=
  peakGo_cancelCE hinv p [] c

/-- The components of a program over an alphabet with traits do not rise. -/
theorem cancelC_res_le_of {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (hinv : ∀ o : O, OpTraits.selfInv o = true → nQ (OpSig.ins o) = nQ (OpSig.outs o))
    (p : Prog O) : Prog.res (cancelC p) ≤ Prog.res p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := resGo_cancelC OpTraits.cost p
  exact ⟨h1, h2, h3, h4, h5, h6, peakGo_cancelC hinv p 0⟩

/-- A self-inverse operation of the value level has as many qubit operands as results. -/
theorem selfInv_nQ_vop (o : VOp) (h : OpTraits.selfInv o = true) :
    nQ (OpSig.ins o) = nQ (OpSig.outs o) := by
  rcases o with ((_ | _ | ⟨a, g⟩ | _ | _ | _) | _) <;> simp_all [OpTraits.selfInv]
  rfl

/-- The components of a value-level program do not rise. -/
theorem cancelC_res_le (p : VProg) : Prog.res (cancelC p) ≤ Prog.res p :=
  cancelC_res_le_of selfInv_nQ_vop p

/-- Two Toffolis around a CNOT that shares a control: the pair cancels under `cancelC` and not
    under `cancel`. -/
def exShared : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <| .op (.inl .alloc) [] [2] <|
  .op (.inl .alloc) [] [3] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [4, 5, 6] <|
  .op (.inl (.gate 2 (.cx 0 1))) [4, 3] [7, 8] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [7, 5, 6] [9, 10, 11] .done

example : (Prog.resGo OpTraits.cost exShared).tof = 2 ∧
    (Prog.resGo OpTraits.cost (cancel OpTraits.selfInv exShared)).tof = 2 ∧
    (Prog.resGo OpTraits.cost (cancelC exShared)).tof = 0 ∧ Linear (cancelC exShared) := by
  decide +kernel

/-- A conditional whose arm holds a cancelling pair of X gates whose second result is joined. -/
def cex : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
  .op (.inl .measure) [1] [2, 3] <|
  .ifBit 3
    (.op (.inl (.gate 1 (.x 0))) [0] [4] <| .op (.inl (.gate 1 (.x 0))) [4] [5] <| .done)
    (.op (.inl (.gate 1 (.h 0))) [0] [6] <| .done)
    [⟨.qubit, 7, 5, 6⟩]
  <| .op (.inl .release) [7] [] <| .op (.inl .release) [2] [] <| .done

example : Linear cex ∧ Linear (cancelC cex) := by
  decide +kernel

/-- A loop whose guard holds a pair of Toffolis around a CNOT on a shared control, with the
    results of the second Toffoli consumed in the guard, and a body that reads an exit value
    of the guard. -/
def exGuard : VProg :=
  .op (.inl .alloc) [] [100] <| .op (.inl .alloc) [] [101] <| .op (.inl .alloc) [] [102] <|
  .op (.inl .alloc) [] [103] <|
  .whileBit
    (.op (.inl (.gate 3 (.ccx 0 1 2))) [1, 2, 3] [5, 6, 7] <|
      .op (.inl (.gate 2 (.cx 0 1))) [5, 4] [8, 9] <|
      .op (.inl (.gate 3 (.ccx 0 1 2))) [8, 6, 7] [10, 11, 12] <|
      .op (.inl (.gate 1 (.h 0))) [10] [14] <| .op (.inl (.gate 1 (.h 0))) [11] [15] <|
      .op (.inl (.gate 1 (.h 0))) [12] [16] <| .op (.inr (.const true)) [] [13] .done)
    13
    (.op (.inl (.gate 1 (.h 0))) [14] [17] .done)
    [⟨.qubit, 20, 1, 100, 17, 14⟩, ⟨.qubit, 21, 2, 101, 15, 15⟩,
      ⟨.qubit, 22, 3, 102, 16, 16⟩, ⟨.qubit, 23, 4, 103, 9, 9⟩] <|
  .op (.inl .release) [20] [] <| .op (.inl .release) [21] [] <|
  .op (.inl .release) [22] [] <| .op (.inl .release) [23] [] .done

/-- A conditional whose first arm holds a pair of Toffolis around a CNOT on a shared
    control, with the results of the second Toffoli consumed in the arm. -/
def exArm : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <| .op (.inl .alloc) [] [2] <|
  .op (.inl .alloc) [] [3] <| .op (.inr (.const true)) [] [20] <|
  .ifBit 20
    (.op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [4, 5, 6] <|
      .op (.inl (.gate 2 (.cx 0 1))) [4, 3] [7, 8] <|
      .op (.inl (.gate 3 (.ccx 0 1 2))) [7, 5, 6] [9, 10, 11] <|
      .op (.inl (.gate 1 (.h 0))) [9] [16] <| .op (.inl (.gate 1 (.h 0))) [10] [17] <|
      .op (.inl (.gate 1 (.h 0))) [11] [18] .done)
    .done
    [⟨.qubit, 12, 16, 0⟩, ⟨.qubit, 13, 17, 1⟩, ⟨.qubit, 14, 18, 2⟩, ⟨.qubit, 15, 8, 3⟩] <|
  .op (.inl .release) [12] [] <| .op (.inl .release) [13] [] <|
  .op (.inl .release) [14] [] <| .op (.inl .release) [15] [] .done

example : Linear exGuard ∧ Linear (cancelC exGuard) ∧
    (Prog.resGo OpTraits.cost (cancelC exGuard)).tof = 0 := by
  decide +kernel

example : Linear exArm ∧ Linear (cancelC exArm) ∧
    (Prog.resGo OpTraits.cost (cancelC exArm)).tof = 0 := by
  decide +kernel

end CatCrypt.Quantum.Dialect
