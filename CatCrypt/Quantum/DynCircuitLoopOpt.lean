/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitLoopRw
public import CatCrypt.Quantum.DynCircuitOpt
public import CatCryptCore.Tactics.ScottInduction

/-!
# Loop optimisation of dynamic circuits

Optimisation passes on the loops `whileBit b body` of dynamic circuits `DCircuit n m`, each a
map `DCircuit n m → DCircuit n m` that preserves the completely positive denotation `denoteCP`
and hence the morphism `toHom` of the traced category `QSysCat (Fin (2 ^ n))`. Each pass is a
rewrite at one node, applied at every node from the leaves up by `DCircuit.bottomUp`. The
rewrites are the trace laws read on the loop `whileBit b body`, the trace of its body-and-test
system (`DCircuit.toHom_whileBit`):

* unrolling (`fbRunω_eq`, the fixed-point equation of the trace): `while b { B }` becomes
  `if b { B; while b { B } }`;
* sliding (dinaturality of the trace, loop-invariant code motion): `P; while b { Q; P }`
  becomes `while b { P; Q }; P` when `P` does not write bit `b`;
* vanishing (a feedback wire that is never entered): a loop on bit `b` after a circuit that
  exits with bit `b` clear is removed;
* yanking (a loop that only forwards its wire): a loop whose body exits with bit `b` clear
  runs its body at most once and becomes `if b { B }`.

The side conditions are decidable syntactic predicates on circuits: `DCircuit.noWrite b c`
(no measurement into bit `b`) and `DCircuit.exitsFalse b c` (every run of `c` ends with bit
`b` clear). Their semantic content is a postcondition on the classical register,
`DCircuit.PostC Q x`: filtering the outcome of the instrument `x` by `Q` leaves `x`
unchanged. A loop satisfies a postcondition by Scott induction along the Kleene chain of its
denotation (`DCircuit.postC_whileLfp`).

The combined pass `DCircuit.optimize` runs the gate-segment optimiser
`DCircuit.optimizeGates` and then the loop simplification `DCircuit.optimizeLoops`
(vanishing and yanking at every node).

Search words: loop optimisation, dynamic circuit, trace laws, loop unrolling, loop-invariant
code motion, loop rotation, dead loop elimination, sliding, vanishing, yanking.

## Main definitions

* `DCircuit.PostC`: every register returned by an instrument satisfies a predicate
* `DCircuit.noWrite`, `DCircuit.exitsFalse`: the syntactic side conditions
* `DCircuit.bottomUp`: a rewrite applied at every node from the leaves up
* `DCircuit.unroll`, `DCircuit.slide`, `DCircuit.removeDeadLoops`, `DCircuit.yankLoops`:
  the four loop passes
* `DCircuit.optimizeLoops`, `DCircuit.optimize`: the loop simplification and its composite
  with the gate-segment optimiser

## Main results

* `DCircuit.postC_whileLfp`: the loop rule for postconditions on the register
* `DCircuit.postC_of_noWrite`, `DCircuit.postC_of_exitsFalse`: soundness of the side
  conditions
* `DCircuit.denoteCP_bottomUp`: a denotation-preserving rewrite stays so at every node
* `DCircuit.denoteCP_seq_whileBit_slide`: the sliding law
* `DCircuit.denoteCP_unroll`, `DCircuit.denoteCP_slide`, `DCircuit.denoteCP_removeDeadLoops`,
  `DCircuit.denoteCP_yankLoops`: the passes preserve the denotation
* `DCircuit.denoteCP_optimize`, `DCircuit.toHom_optimize`: the combined pass preserves the
  denotation and the morphism of `QSysCat`
-/

@[expose] public section

set_option autoImplicit false

open OmegaCompletePartialOrder

noncomputable section

namespace CatCrypt.Quantum

namespace DCircuit

variable {n m : ℕ}

/-! ## Postconditions on the classical register -/

section PostC

variable {α β : Type}

/-- The filter of a predicate: keep an outcome satisfying `Q`, discard the others. -/
def filt (Q : α → Bool) (t : α) : CPComp (2 ^ n) α :=
  if Q t then CPComp.qpure t else CPComp.qfail

/-- Every outcome of the instrument `x` satisfies `Q`: filtering by `Q` leaves `x` unchanged. -/
def PostC (Q : α → Bool) (x : CPComp (2 ^ n) α) : Prop :=
  x.qbind (filt Q) = x

/-- After an instrument whose outcomes satisfy `Q`, continuations that agree on `Q` agree. -/
theorem PostC.qbind_congr {Q : α → Bool} {x : CPComp (2 ^ n) α} (h : PostC Q x)
    {F G : α → CPComp (2 ^ n) β} (hFG : ∀ t, Q t = true → F t = G t) :
    x.qbind F = x.qbind G := by
  have key : ∀ H : α → CPComp (2 ^ n) β,
      x.qbind H = x.qbind fun t => if Q t then H t else CPComp.qfail := by
    intro H
    conv_lhs => rw [← h]
    rw [CPComp.qbind_assoc]
    congr 1
    funext t
    by_cases hq : Q t <;> simp [filt, hq, CPComp.qpure_qbind, CPComp.qfail_qbind]
  rw [key F, key G]
  congr 1
  funext t
  by_cases hq : Q t <;> simp [hq, hFG]

/-- A postcondition implies every weaker one. -/
theorem PostC.mono {Q Q' : α → Bool} {x : CPComp (2 ^ n) α} (h : PostC Q' x)
    (hQ : ∀ t, Q' t = true → Q t = true) : PostC Q x := by
  unfold PostC
  rw [h.qbind_congr (G := CPComp.qpure) fun t ht => by simp [filt, hQ t ht],
    CPComp.qbind_qpure]

/-- The trivial postcondition. -/
theorem postC_true (x : CPComp (2 ^ n) α) : PostC (fun _ => true) x := by
  unfold PostC
  have e : (filt (n := n) fun _ : α => true) = CPComp.qpure := by
    funext t
    simp [filt]
  rw [e, CPComp.qbind_qpure]

/-- A pure outcome satisfies `Q` when it does. -/
theorem postC_qpure {Q : α → Bool} {t : α} (h : Q t = true) :
    PostC Q (CPComp.qpure t : CPComp (2 ^ n) α) := by
  simp [PostC, CPComp.qpure_qbind, filt, h]

/-- The zero instrument satisfies every postcondition. -/
theorem postC_qfail (Q : α → Bool) : PostC Q (CPComp.qfail : CPComp (2 ^ n) α) :=
  CPComp.qfail_qbind _

/-- Sequencing: outcomes of `x` satisfy `Q` and each continuation from such an outcome gives
outcomes satisfying `Q'`. -/
theorem PostC.qbind {Q : α → Bool} {Q' : β → Bool} {x : CPComp (2 ^ n) α}
    {f : α → CPComp (2 ^ n) β} (hx : PostC Q x) (hf : ∀ t, Q t = true → PostC Q' (f t)) :
    PostC Q' (x.qbind f) := by
  unfold PostC
  rw [CPComp.qbind_assoc]
  exact hx.qbind_congr fun t ht => hf t ht

end PostC

/-- **Loop rule for postconditions.** If the body preserves `J` from every register satisfying
`J` with bit `b` set, then the loop from a register satisfying `J` exits on registers
satisfying `J` with bit `b` clear. -/
theorem postC_whileLfp (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m)) (J : CReg m → Bool)
    (hB : ∀ t, J t = true → t b = true → PostC J (B t)) :
    ∀ t, J t = true → PostC (fun u => J u && !u b) (whileLfp b B t) := by
  unfold whileLfp
  scott_induction
  case hP =>
    intro c hc t ht
    change PostC _ (ωSup (c.map (Pi.evalOrderHom t)))
    unfold PostC
    rw [CPComp.ωSup_qbind]
    congr 1
    ext1
    funext k
    exact hc k t ht
  case h0 => exact fun t _ => postC_qfail _
  case hstep =>
    intro y hy t ht
    change PostC _ (loopStep b B y t)
    unfold loopStep
    split
    next h => exact (hB t ht h).qbind fun u hu => hy u hu
    next h => exact postC_qpure (by simp [ht, h])

/-! ## The syntactic side conditions -/

/-- The circuit contains no measurement into bit `b` and no assignment of the register. -/
def noWrite (b : Fin m) : DCircuit n m → Bool
  | .measure _ b' => b' != b
  | .seq c₁ c₂ => noWrite b c₁ && noWrite b c₂
  | .ifBit _ c₁ c₂ => noWrite b c₁ && noWrite b c₂
  | .whileBit _ body => noWrite b body
  | .assign _ => false
  | _ => true

/-- Every run of the circuit ends with bit `b` clear: it ends with a loop on bit `b`, possibly
followed by a circuit that does not write bit `b`, or with a conditional of two such
circuits. -/
def exitsFalse (b : Fin m) : DCircuit n m → Bool
  | .seq c₁ c₂ => exitsFalse b c₂ || (exitsFalse b c₁ && noWrite b c₂)
  | .ifBit _ c₁ c₂ => exitsFalse b c₁ && exitsFalse b c₂
  | .whileBit b' _ => b' == b
  | _ => false

/-- **Soundness of `noWrite`.** A circuit that does not write bit `b` returns registers with
the value of bit `b` it started from. -/
theorem postC_of_noWrite (b : Fin m) (c : DCircuit n m) (h : noWrite b c = true)
    (s : CReg m) (v : Bool) (hv : s b = v) :
    PostC (fun u => u b == v) (c.denoteCP s) := by
  induction c generalizing s with
  | assign f => simp [noWrite] at h
  | skip => exact postC_qpure (by simp [hv])
  | gate g => exact (postC_true _).qbind fun _ _ => postC_qpure (by simp [hv])
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [noWrite, Bool.and_eq_true] at h
    exact (ih₁ h.1 s hv).qbind fun t ht => ih₂ h.2 t (by simpa using ht)
  | measure i b' =>
    refine (postC_true _).qbind fun r _ => postC_qpure ?_
    simp only [noWrite, bne_iff_ne, ne_eq] at h
    simp [Function.update_of_ne (Ne.symm h), hv]
  | reset i => exact (postC_true _).qbind fun _ _ => postC_qpure (by simp [hv])
  | ifBit b' c₁ c₂ ih₁ ih₂ =>
    simp only [noWrite, Bool.and_eq_true] at h
    simp only [denoteCP]
    split
    · exact ih₁ h.1 s hv
    · exact ih₂ h.2 s hv
  | whileBit b' body ih =>
    refine (postC_whileLfp b' body.denoteCP (fun u => u b == v)
      (fun t ht _ => ih h t (by simpa using ht)) s (by simp [hv])).mono ?_
    intro u hu
    simp only [Bool.and_eq_true] at hu
    exact hu.1

/-- **Soundness of `exitsFalse`.** A circuit with `exitsFalse b` returns registers with bit `b`
clear. -/
theorem postC_of_exitsFalse (b : Fin m) (c : DCircuit n m) (h : exitsFalse b c = true)
    (s : CReg m) : PostC (fun u => !u b) (c.denoteCP s) := by
  induction c generalizing s with
  | assign f => simp [exitsFalse] at h
  | skip => simp [exitsFalse] at h
  | gate g => simp [exitsFalse] at h
  | measure i b' => simp [exitsFalse] at h
  | reset i => simp [exitsFalse] at h
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [exitsFalse, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact (postC_true _).qbind fun t _ => ih₂ h t
    · refine (ih₁ h.1 s).qbind fun t ht => ?_
      refine (postC_of_noWrite b c₂ h.2 t false (by simpa using ht)).mono ?_
      intro u hu
      simpa using hu
  | ifBit b' c₁ c₂ ih₁ ih₂ =>
    simp only [exitsFalse, Bool.and_eq_true] at h
    simp only [denoteCP]
    split
    · exact ih₁ h.1 s
    · exact ih₂ h.2 s
  | whileBit b' body _ =>
    simp only [exitsFalse, beq_iff_eq] at h
    subst h
    refine (postC_whileLfp b' body.denoteCP (fun _ => true)
      (fun t _ _ => postC_true _) s rfl).mono ?_
    intro u hu
    simpa using hu

/-! ## Rewriting at every node -/

/-- The rewrite `f` applied at every node, from the leaves up. -/
def bottomUp (f : DCircuit n m → DCircuit n m) : DCircuit n m → DCircuit n m
  | .seq c₁ c₂ => f (.seq (bottomUp f c₁) (bottomUp f c₂))
  | .ifBit b c₁ c₂ => f (.ifBit b (bottomUp f c₁) (bottomUp f c₂))
  | .whileBit b body => f (.whileBit b (bottomUp f body))
  | c => f c

/-- A rewrite that preserves the denotation preserves it when applied at every node. -/
theorem denoteCP_bottomUp (f : DCircuit n m → DCircuit n m)
    (hf : ∀ c, (f c).denoteCP = c.denoteCP) (c : DCircuit n m) :
    (bottomUp f c).denoteCP = c.denoteCP := by
  induction c with
  | skip => exact hf _
  | gate g => exact hf _
  | measure i b => exact hf _
  | reset i => exact hf _
  | assign f => exact hf _
  | seq c₁ c₂ ih₁ ih₂ =>
    rw [bottomUp, hf]
    funext s
    simp only [denoteCP, ih₁, ih₂]
  | ifBit b c₁ c₂ ih₁ ih₂ =>
    rw [bottomUp, hf]
    funext s
    simp only [denoteCP, ih₁, ih₂]
  | whileBit b body ih =>
    rw [bottomUp, hf]
    simp only [denoteCP, ih]

/-- Circuits with the same denotation have the same morphism of `QSysCat`. -/
theorem toHom_eq_of_denoteCP_eq {c c' : DCircuit n m} (h : c.denoteCP = c'.denoteCP) :
    toHom c = toHom c' := by
  unfold toHom toQRSys
  rw [h]

/-! ## Unrolling -/

/-- Unrolling one iteration of a loop: `while b { B }` becomes `if b { B; while b { B } }`. -/
def unrollStep : DCircuit n m → DCircuit n m
  | .whileBit b body => .ifBit b (.seq body (.whileBit b body)) .skip
  | c => c

/-- Unrolling at one node preserves the denotation. -/
theorem denoteCP_unrollStep (c : DCircuit n m) : (unrollStep c).denoteCP = c.denoteCP := by
  cases c with
  | whileBit b body =>
    funext s
    loop_rw [unrollStep]
    rfl
  | _ => rfl

/-- Unrolling of one iteration of every loop. -/
def unroll (c : DCircuit n m) : DCircuit n m :=
  bottomUp unrollStep c

/-- Unrolling preserves the denotation. -/
theorem denoteCP_unroll (c : DCircuit n m) : (unroll c).denoteCP = c.denoteCP :=
  denoteCP_bottomUp _ denoteCP_unrollStep c

/-! ## Sliding -/

/-- **The sliding law** (dinaturality of the trace). When `p` does not write bit `b`,
`while b { p; q }; p` and `p; while b { q; p }` denote the same arrow. -/
theorem denoteCP_seq_whileBit_slide (b : Fin m) (p q : DCircuit n m)
    (h : noWrite b p = true) :
    (DCircuit.seq (.whileBit b (.seq p q)) p).denoteCP =
      (DCircuit.seq p (.whileBit b (.seq q p))).denoteCP := by
  have hk : ∀ k s,
      ((loopStep b (DCircuit.seq p q).denoteCP)^[k] (fun _ => CPComp.qfail) s).qbind
          p.denoteCP =
        (p.denoteCP s).qbind
          ((loopStep b (DCircuit.seq q p).denoteCP)^[k] fun _ => CPComp.qfail) := by
    intro k
    induction k with
    | zero =>
      intro s
      simp [CPComp.qfail_qbind, CPComp.qbind_qfail]
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases hs : s b
      · simp only [loopStep, hs, ite_true]
        change (((p.denoteCP s).qbind q.denoteCP).qbind _).qbind p.denoteCP =
          (p.denoteCP s).qbind fun t => if t b = true then
            ((q.denoteCP t).qbind p.denoteCP).qbind _ else CPComp.qpure t
        simp only [CPComp.qbind_assoc, ih]
        refine (postC_of_noWrite b p h s true hs).qbind_congr fun t ht => ?_
        grind
      · simp only [loopStep, hs, Bool.false_eq_true, ite_false, CPComp.qpure_qbind]
        conv_lhs => rw [← CPComp.qbind_qpure (p.denoteCP s)]
        refine (postC_of_noWrite b p h s false (by simpa using hs)).qbind_congr
          fun t ht => ?_
        grind [loopStep]
  funext s
  let c₁ := fixedPoints.iterateChain (α := CReg m → CPComp (2 ^ n) (CReg m))
    (loopStepC b (DCircuit.seq p q).denoteCP).toOrderHom (fun _ => CPComp.qfail) (fail_le _)
  let c₂ := fixedPoints.iterateChain (α := CReg m → CPComp (2 ^ n) (CReg m))
    (loopStepC b (DCircuit.seq q p).denoteCP).toOrderHom (fun _ => CPComp.qfail) (fail_le _)
  change (ωSup (c₁.map (Pi.evalOrderHom s))).qbind p.denoteCP = (p.denoteCP s).qbind (ωSup c₂)
  rw [CPComp.ωSup_qbind, CPComp.qbind_ωSup]
  congr 1
  ext1
  funext k
  exact hk k s

open Classical in
/-- Sliding at one node: `p; while b { q; p }` becomes `while b { p; q }; p` when `p` does not
write bit `b` (loop rotation, loop-invariant code motion of the body suffix `p`). -/
def slideStep : DCircuit n m → DCircuit n m
  | .seq p (.whileBit b (.seq q p')) =>
    if p = p' ∧ noWrite b p = true then .seq (.whileBit b (.seq p q)) p
    else .seq p (.whileBit b (.seq q p'))
  | c => c

/-- Sliding at one node preserves the denotation. -/
theorem denoteCP_slideStep (c : DCircuit n m) : (slideStep c).denoteCP = c.denoteCP := by
  unfold slideStep
  split
  next p b q p' =>
    split
    next h =>
      obtain ⟨rfl, hw⟩ := h
      exact denoteCP_seq_whileBit_slide b p q hw
    next => rfl
  next => rfl

/-- Sliding at every node. -/
def slide (c : DCircuit n m) : DCircuit n m :=
  bottomUp slideStep c

/-- Sliding preserves the denotation. -/
theorem denoteCP_slide (c : DCircuit n m) : (slide c).denoteCP = c.denoteCP :=
  denoteCP_bottomUp _ denoteCP_slideStep c

/-! ## Vanishing: dead loops -/

/-- A loop on bit `b` after a circuit that exits with bit `b` clear is never entered. -/
theorem denoteCP_seq_whileBit_of_exitsFalse (b : Fin m) (x body : DCircuit n m)
    (h : exitsFalse b x = true) :
    (DCircuit.seq x (.whileBit b body)).denoteCP = x.denoteCP := by
  funext s
  change (x.denoteCP s).qbind (denoteCP (.whileBit b body)) = _
  rw [(postC_of_exitsFalse b x h s).qbind_congr (G := CPComp.qpure)
    fun t ht => denoteCP_whileBit_of_not b body t (by simpa using ht), CPComp.qbind_qpure]

/-- A loop on bit `b` after a circuit that exits with bit `b` clear is never entered, inside a
sequence. -/
theorem denoteCP_seq_whileBit_seq_of_exitsFalse (b : Fin m) (x body z : DCircuit n m)
    (h : exitsFalse b x = true) :
    (DCircuit.seq x (.seq (.whileBit b body) z)).denoteCP = (DCircuit.seq x z).denoteCP := by
  funext s
  change (x.denoteCP s).qbind (fun t => (denoteCP (.whileBit b body) t).qbind z.denoteCP) =
    (x.denoteCP s).qbind z.denoteCP
  refine (postC_of_exitsFalse b x h s).qbind_congr fun t ht => ?_
  rw [denoteCP_whileBit_of_not b body t (by simpa using ht), CPComp.qpure_qbind]

/-- Removal of a dead loop at one node. -/
def deadStep : DCircuit n m → DCircuit n m
  | .seq x (.whileBit b body) =>
    if exitsFalse b x then x else .seq x (.whileBit b body)
  | .seq x (.seq (.whileBit b body) z) =>
    if exitsFalse b x then .seq x z else .seq x (.seq (.whileBit b body) z)
  | c => c

/-- Removal of a dead loop at one node preserves the denotation. -/
theorem denoteCP_deadStep (c : DCircuit n m) : (deadStep c).denoteCP = c.denoteCP := by
  unfold deadStep
  split
  next x b body =>
    split
    next h => exact (denoteCP_seq_whileBit_of_exitsFalse b x body h).symm
    next => rfl
  next x b body z =>
    split
    next h => exact (denoteCP_seq_whileBit_seq_of_exitsFalse b x body z h).symm
    next => rfl
  next => rfl

/-- Removal of dead loops at every node. -/
def removeDeadLoops (c : DCircuit n m) : DCircuit n m :=
  bottomUp deadStep c

/-- Removal of dead loops preserves the denotation. -/
theorem denoteCP_removeDeadLoops (c : DCircuit n m) :
    (removeDeadLoops c).denoteCP = c.denoteCP :=
  denoteCP_bottomUp _ denoteCP_deadStep c

/-! ## Yanking: loops that run at most once -/

/-- A loop whose body exits with bit `b` clear runs its body at most once. -/
theorem denoteCP_whileBit_of_exitsFalse (b : Fin m) (body : DCircuit n m)
    (h : exitsFalse b body = true) :
    (DCircuit.whileBit b body).denoteCP = (DCircuit.ifBit b body .skip).denoteCP := by
  funext s
  loop_rw
  by_cases hs : s b
  · simp only [hs, ite_true]
    rw [(postC_of_exitsFalse b body h s).qbind_congr (G := CPComp.qpure)
      fun t ht => denoteCP_whileBit_of_not b body t (by simpa using ht), CPComp.qbind_qpure]
    simp [denoteCP, hs]
  · simp [hs, denoteCP]

/-- Yanking at one node: a loop whose body exits with bit `b` clear becomes a conditional. -/
def yankStep : DCircuit n m → DCircuit n m
  | .whileBit b body => if exitsFalse b body then .ifBit b body .skip else .whileBit b body
  | c => c

/-- Yanking at one node preserves the denotation. -/
theorem denoteCP_yankStep (c : DCircuit n m) : (yankStep c).denoteCP = c.denoteCP := by
  unfold yankStep
  split
  next b body =>
    split
    next h => exact (denoteCP_whileBit_of_exitsFalse b body h).symm
    next => rfl
  next => rfl

/-- Yanking at every node. -/
def yankLoops (c : DCircuit n m) : DCircuit n m :=
  bottomUp yankStep c

/-- Yanking preserves the denotation. -/
theorem denoteCP_yankLoops (c : DCircuit n m) : (yankLoops c).denoteCP = c.denoteCP :=
  denoteCP_bottomUp _ denoteCP_yankStep c

/-! ## The combined pass -/

/-- The loop simplification: dead-loop removal, then yanking, at every node. -/
def optimizeLoops (c : DCircuit n m) : DCircuit n m :=
  bottomUp (fun c => yankStep (deadStep c)) c

/-- The loop simplification preserves the denotation. -/
theorem denoteCP_optimizeLoops (c : DCircuit n m) :
    (optimizeLoops c).denoteCP = c.denoteCP :=
  denoteCP_bottomUp _ (fun c => (denoteCP_yankStep _).trans (denoteCP_deadStep c)) c

/-- The optimiser of dynamic circuits: the gate-segment optimisation, then the loop
simplification. -/
def optimize (c : DCircuit n m) : DCircuit n m :=
  optimizeLoops (optimizeGates c)

/-- The optimiser preserves the denotation. -/
theorem denoteCP_optimize (c : DCircuit n m) : (optimize c).denoteCP = c.denoteCP :=
  (denoteCP_optimizeLoops _).trans (denoteCP_optimizeGates c)

/-- The optimiser preserves the morphism of the traced category `QSysCat (Fin (2 ^ n))`. -/
theorem toHom_optimize (c : DCircuit n m) : toHom (optimize c) = toHom c :=
  toHom_eq_of_denoteCP_eq (denoteCP_optimize c)

end DCircuit

end CatCrypt.Quantum
