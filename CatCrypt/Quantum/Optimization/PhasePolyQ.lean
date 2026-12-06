/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.PhasePolyExtract
public import CatCrypt.Quantum.RzQGates
public import CatCrypt.Quantum.Optimization.GateFloat
public meta import CatCrypt.Quantum.Optimization.PhasePolyExtract
public meta import CatCrypt.Quantum.RzQGates
public meta import CatCrypt.Quantum.Optimization.GateFloat

/-!
# The phase-polynomial pass, over rational angles

`phasePolynomialOpt` is the Amy–Maslov–Mosca reducer and is proved correct
(`PhasePolyExtract.phasePolynomialOpt_unitaryCorrect`). It does not run: its
terms carry real angles, so `isZeroAngle` is `decide (θ = 0)` on a real and
`termToGates` emits `Gate.Rz q θ` with an angle nothing can print.

This is the same pass with `AngleQ` in place of `ℝ`. The algorithm is
unchanged — the same parity tracking, the same quadratic merge — and the
angles are exact rationals, so it evaluates. The bridge is `toRealTerm`:
mapping it over a `Q`-term list gives exactly the real pass's term list, so
`termsU_mergeTerms` and `resynthesizeCircuit_circuitUnitary` transfer rather
than being reproved.

Emission goes through `RzQGates.quarterGates`, which turns the merged angle
into `Z`, `S` and `T` gates. That is where the T-count moves: two `T`s on the
same parity merge to an `S`, which costs none.

## Main definitions

* `ParityTermQ`, `toRealTerm` — the term with a rational angle, and the bridge.
* `extractQ`, `mergeTermsQ`, `resynthesizeQ` — the pass.
* `phasePolyOptQ` — the whole pass on a circuit, `none` off the fragment.
* `absorb`, `foldPhases` — phase folding: each rotation is carried backwards
  as the phase diagonal of a parity, through `CNOT`s, rotations and gates on
  other wires (an `H` among them), and merged into the earlier rotation of the
  same parity.
* `phasePolyQPass` — phase folding on a circuit, merged angles emitted as
  `Z`/`S`/`T`.

## Main results

* `unitaryDenote_phasePolyOptQ` — it preserves the unitary-channel semantics.
* `gateEmbedding_comm_phaseDiag` — a gate on wires outside a parity commutes
  with the parity's phase diagonal.
* `revU_absorb`, `foldPhases_circuitUnitary` — folding preserves the unitary.
* `phasePolyQPass_unitaryCorrect` — the pass preserves the unitary-channel
  semantics.

## References

* Amy, Maslov, Mosca — Polynomial-time T-depth optimization of Clifford+T
  circuits via matroid partitioning, IEEE Trans. on CAD, 2014
* Nam, Ross, Su, Childs, Maslov — Automated optimization of large quantum
  circuits with continuous parameters, npj Quantum Information, 2018
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.PhasePolyQ

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.RotationMergingV2
open CatCrypt.Quantum.Optimization.RotationMerging
open CatCrypt.Quantum.Optimization.PhasePolyExtract
open CatCrypt.Quantum.RzQGates
open CatCrypt.Quantum.Optimization.ZXBridge
open CatCrypt.Quantum.Optimization.PhasePolySemantics
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits disjointQubits)
open CatCrypt.Quantum.Optimization.GateFloat (gateEmbedding_disjoint_comm)

variable {n : ℕ}

/-! ## Terms with a rational angle -/

/-- A parity term whose angle is an exact rational multiple of `π`. -/
structure ParityTermQ (n : ℕ) where
  /-- Qubit indices whose parity this term represents. -/
  parity : List (Fin n)
  /-- The angle, as a rational number of half turns. -/
  angle : AngleQ

/-- The real-angled term a rational one denotes. This is the bridge: every
    statement about the real pass applies to the image of a `Q`-term list. -/
noncomputable def toRealTerm (t : ParityTermQ n) : ParityTerm n :=
  ⟨t.parity, AngleQ.toReal t.angle⟩

@[simp] theorem toRealTerm_parity (t : ParityTermQ n) :
    (toRealTerm t).parity = t.parity := rfl

@[simp] theorem toRealTerm_angle (t : ParityTermQ n) :
    (toRealTerm t).angle = AngleQ.toReal t.angle := rfl

/-! ## Reading a gate's angle -/

/-- The wire and rational angle of a discrete rotation. `Rz` is refused: its
    angle is an opaque real, so a segment containing one is not in this pass's
    fragment. An `RzQ` angle `a + b·π` is read as `b` when `a = 0` and refused
    otherwise. -/
def isRzGateQ : Gate n → Option (Fin n × AngleQ)
  | .T i => some (i, 1 / 4)
  | .Tdg i => some (i, -(1 / 4))
  | .S i => some (i, 1 / 2)
  | .Z i => some (i, 1)
  | .RzQ i a => if a.a = 0 then some (i, a.b) else none
  | _ => none

/-- **What the rational reader reads, the real one reads too.** -/
theorem isRzGate_of_isRzGateQ {g : Gate n} {q : Fin n} {a : AngleQ}
    (h : isRzGateQ g = some (q, a)) :
    isRzGate g = some (q, AngleQ.toReal a) := by
  cases g <;>
    simp only [isRzGateQ, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    simp only [isRzGate, Option.some.injEq, Prod.mk.injEq, true_and]
    show _ = ((_ : ℚ) : ℝ) * Real.pi
    push_cast; ring
  · obtain ⟨rfl, rfl⟩ := h
    simp only [isRzGate, Option.some.injEq, Prod.mk.injEq, true_and]
    show _ = ((_ : ℚ) : ℝ) * Real.pi
    push_cast; ring
  · obtain ⟨rfl, rfl⟩ := h
    simp only [isRzGate, Option.some.injEq, Prod.mk.injEq, true_and]
    show _ = ((_ : ℚ) : ℝ) * Real.pi
    push_cast; ring
  · obtain ⟨rfl, rfl⟩ := h
    simp only [isRzGate, Option.some.injEq, Prod.mk.injEq, true_and]
    show _ = ((_ : ℚ) : ℝ) * Real.pi
    push_cast; ring
  · split_ifs at h with ha
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [isRzGate, PiLin.toReal, ha, QasmAngle.toReal]

/-- Whether this pass can read a gate: a `CNOT` or a discrete rotation, an
    `RzQ` angle `a + b·π` only when `a = 0`. -/
def isPolyGateQ : Gate n → Bool
  | .CNOT _ _ => true
  | .T _ => true
  | .Tdg _ => true
  | .S _ => true
  | .Z _ => true
  | .RzQ _ a => a.a == 0
  | _ => false

theorem isPolyGateQ_cases {g : Gate n} (h : isPolyGateQ g = true) :
    (∃ q a, isRzGateQ g = some (q, a)) ∨ (∃ c t, g = Gate.CNOT c t) := by
  match g, h with
  | .T i, _ => exact Or.inl ⟨i, 1 / 4, rfl⟩
  | .Tdg i, _ => exact Or.inl ⟨i, -(1 / 4), rfl⟩
  | .S i, _ => exact Or.inl ⟨i, 1 / 2, rfl⟩
  | .Z i, _ => exact Or.inl ⟨i, 1, rfl⟩
  | .RzQ i a, h => exact Or.inl ⟨i, a.b, by simp_all [isRzGateQ, isPolyGateQ]⟩
  | .CNOT c t, _ => exact Or.inr ⟨c, t, rfl⟩

/-! ## The polynomial, over rational angles -/

structure PhasePolynomialQ (n : ℕ) where
  /-- Parity-angle terms. -/
  terms : List (ParityTermQ n)
  /-- CNOT structure. -/
  cnots : List (Fin n × Fin n)

/-- The real-angled polynomial a rational one denotes. -/
noncomputable def toRealPP (pp : PhasePolynomialQ n) : PhasePolynomial n :=
  ⟨pp.terms.map toRealTerm, pp.cnots⟩

/-- `applyCNOTToParity` on a parity state stored as a vector of wire lists. -/
def cnotStateV (v : Vector (List (Fin n)) n) (c t : Fin n) : Vector (List (Fin n)) n :=
  if c == t then v
  else v.set t.val (v[c].foldl (fun acc q => toggleMember q acc) v[t])

theorem cnotStateV_get (v : Vector (List (Fin n)) n) (c t : Fin n) :
    (fun i : Fin n => (cnotStateV v c t)[i]) = applyCNOTToParity (fun i => v[i]) c t := by
  funext i
  unfold cnotStateV applyCNOTToParity
  by_cases h : (c == t) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    by_cases hi : i = t
    · subst hi; simp
    · have hv : t.val ≠ i.val := fun h => hi (Fin.ext h).symm
      simp [hi, hv]

/-- The extraction loop with the parity state stored as a vector: a lookup
    reads an entry rather than evaluating a chain of `applyCNOTToParity`
    closures, whose cost doubles with every `CNOT` whose target is read. -/
def extractQV : List (Gate n) → Vector (List (Fin n)) n →
    List (ParityTermQ n) → List (Fin n × Fin n) → PhasePolynomialQ n
  | [], _, terms, cnots => ⟨terms.reverse, cnots.reverse⟩
  | g :: rest, v, terms, cnots =>
    match isRzGateQ g with
    | some (q, a) => extractQV rest v (⟨v[q], a⟩ :: terms) cnots
    | none =>
      match g with
      | .CNOT c t => extractQV rest (cnotStateV v c t) terms ((c, t) :: cnots)
      | _ => extractQV rest v terms cnots

/-- Extraction, over rational angles. The parity tracking and the `CNOT`
    bookkeeping are the real pass's; only the angle type differs. -/
def extractQ (gs : List (Gate n)) : PhasePolynomialQ n :=
  let rec go : List (Gate n) → ParityState n →
      List (ParityTermQ n) → List (Fin n × Fin n) → PhasePolynomialQ n
    | [], _, terms, cnots => ⟨terms.reverse, cnots.reverse⟩
    | g :: rest, ps, terms, cnots =>
      match isRzGateQ g with
      | some (q, a) => go rest ps (⟨ps q, a⟩ :: terms) cnots
      | none =>
        match g with
        | .CNOT c t => go rest (applyCNOTToParity ps c t) terms ((c, t) :: cnots)
        | _ => go rest ps terms cnots
  extractQV gs (Vector.ofFn (initParityState n)) [] []

/-- **The vector loop is the closure loop.** -/
theorem extractQV_eq : ∀ (gs : List (Gate n)) (v : Vector (List (Fin n)) n)
    (terms : List (ParityTermQ n)) (cnots : List (Fin n × Fin n)),
    extractQV gs v terms cnots = extractQ.go gs (fun i => v[i]) terms cnots := by
  intro gs
  induction gs with
  | nil => intro v terms cnots; rfl
  | cons g rest ih =>
    intro v terms cnots
    simp only [extractQV, extractQ.go]
    split
    · exact ih _ _ _
    · split
      · rw [ih, cnotStateV_get]
      · exact ih _ _ _

/-- **The rational extraction is the real one.** -/
theorem toRealPP_extractQ_go : ∀ (gs : List (Gate n)) (ps : ParityState n)
    (terms : List (ParityTermQ n)) (cnots : List (Fin n × Fin n)),
    (∀ g ∈ gs, isPolyGateQ g = true) →
    toRealPP (extractQ.go gs ps terms cnots)
      = extractPhasePolynomial.go gs ps (terms.map toRealTerm) cnots := by
  intro gs
  induction gs with
  | nil =>
    intro ps terms cnots _
    show (⟨(terms.reverse).map toRealTerm, cnots.reverse⟩ : PhasePolynomial n)
      = ⟨(terms.map toRealTerm).reverse, cnots.reverse⟩
    rw [List.map_reverse]
  | cons g rest ih =>
    intro ps terms cnots hgs
    have hrest : ∀ g' ∈ rest, isPolyGateQ g' = true :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')
    rcases isPolyGateQ_cases (hgs g (List.mem_cons_self ..)) with ⟨q, a, hrz⟩ | ⟨c, t, rfl⟩
    · have hq : extractQ.go (g :: rest) ps terms cnots
          = extractQ.go rest ps (⟨ps q, a⟩ :: terms) cnots := by
        simp only [extractQ.go, hrz]
      have hr : extractPhasePolynomial.go (g :: rest) ps (terms.map toRealTerm) cnots
          = extractPhasePolynomial.go rest ps
              (⟨ps q, AngleQ.toReal a⟩ :: terms.map toRealTerm) cnots := by
        simp only [extractPhasePolynomial.go, isRzGate_of_isRzGateQ hrz]
      rw [hq, hr, ih ps _ cnots hrest]
      rfl
    · have hq : extractQ.go (Gate.CNOT c t :: rest) ps terms cnots
          = extractQ.go rest (applyCNOTToParity ps c t) terms ((c, t) :: cnots) := by
        simp only [extractQ.go, isRzGateQ]
      have hr : extractPhasePolynomial.go (Gate.CNOT c t :: rest) ps
            (terms.map toRealTerm) cnots
          = extractPhasePolynomial.go rest (applyCNOTToParity ps c t)
              (terms.map toRealTerm) ((c, t) :: cnots) := by
        simp only [extractPhasePolynomial.go, isRzGate]
      rw [hq, hr, ih _ terms _ hrest]

theorem toRealPP_extractQ (gs : List (Gate n))
    (hgs : ∀ g ∈ gs, isPolyGateQ g = true) :
    toRealPP (extractQ gs) = extractPhasePolynomial gs := by
  have hinit : (fun i : Fin n => (Vector.ofFn (initParityState n))[i]) = initParityState n := by
    funext i; exact Vector.getElem_ofFn _
  rw [extractQ, extractQV_eq, hinit]
  exact toRealPP_extractQ_go gs (initParityState n) [] [] hgs

/-! ## Merging, over rational angles

The scan is the real pass's, and the only operation it performs on an angle is
addition, which `AngleQ.toReal` preserves. Mapping `toRealTerm` over the result
is therefore the real merge of the mapped input, so `termsU_mergeTerms`
transfers rather than being reproved. -/

/-- One step of the merge scan. -/
def mergeStepQ (t : ParityTermQ n) :
    List (ParityTermQ n) × Bool → ParityTermQ n → List (ParityTermQ n) × Bool :=
  fun p t' =>
    if !p.2 && (t.parity == t'.parity) then
      (⟨t'.parity, t'.angle + t.angle⟩ :: p.1, true)
    else (t' :: p.1, p.2)

/-- **The scan commutes with the bridge.** -/
theorem mergeStepQ_map (t : ParityTermQ n) :
    ∀ (l a0 : List (ParityTermQ n)) (b0 : Bool),
      (List.foldl (mergeStepQ t) (a0, b0) l).1.map toRealTerm
          = (List.foldl (mergeStep (toRealTerm t))
              (a0.map toRealTerm, b0) (l.map toRealTerm)).1
        ∧ (List.foldl (mergeStepQ t) (a0, b0) l).2
          = (List.foldl (mergeStep (toRealTerm t))
              (a0.map toRealTerm, b0) (l.map toRealTerm)).2 := by
  intro l
  induction l with
  | nil => intro a0 b0; exact ⟨rfl, rfl⟩
  | cons t' rest ih =>
    intro a0 b0
    by_cases hc : (!b0 && (t.parity == t'.parity)) = true
    · have hq : mergeStepQ t (a0, b0) t'
          = (⟨t'.parity, t'.angle + t.angle⟩ :: a0, true) := by
        rw [mergeStepQ]; exact ite_eq_left hc
      have hr : mergeStep (toRealTerm t) (a0.map toRealTerm, b0) (toRealTerm t')
          = (⟨t'.parity, AngleQ.toReal t'.angle + AngleQ.toReal t.angle⟩ ::
              a0.map toRealTerm, true) := by
        rw [mergeStep]; exact ite_eq_left hc
      show _ ∧ _
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, hq, hr]
      have := ih (⟨t'.parity, t'.angle + t.angle⟩ :: a0) true
      rw [List.map_cons] at this
      show _ ∧ _
      refine ⟨?_, ?_⟩
      · rw [this.1]; congr 2; rw [toRealTerm]; simp
      · rw [this.2]; congr 2; rw [toRealTerm]; simp
    · have hq : mergeStepQ t (a0, b0) t' = (t' :: a0, b0) := by
        rw [mergeStepQ]; exact ite_eq_right hc
      have hr : mergeStep (toRealTerm t) (a0.map toRealTerm, b0) (toRealTerm t')
          = (toRealTerm t' :: a0.map toRealTerm, b0) := by
        rw [mergeStep]; exact ite_eq_right hc
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, hq, hr]
      have := ih (t' :: a0) b0
      rw [List.map_cons] at this
      exact this

/-- The quadratic merge scan, over rational angles. -/
def mergeTermsQ (terms : List (ParityTermQ n)) : List (ParityTermQ n) :=
  let rec go : List (ParityTermQ n) → List (ParityTermQ n) → List (ParityTermQ n)
    | [], acc => acc.reverse
    | t :: rest, acc =>
      if (acc.foldl (mergeStepQ t) ([], false)).2 then
        go rest (acc.foldl (mergeStepQ t) ([], false)).1.reverse
      else go rest (t :: acc)
  go terms []

theorem mergeTermsQ_go_map : ∀ (l acc : List (ParityTermQ n)),
    (mergeTermsQ.go l acc).map toRealTerm
      = mergeTerms.go (l.map toRealTerm) (acc.map toRealTerm) := by
  intro l
  induction l with
  | nil =>
    intro acc
    show (acc.reverse).map toRealTerm = (acc.map toRealTerm).reverse
    rw [List.map_reverse]
  | cons t rest ih =>
    intro acc
    obtain ⟨h1, h2⟩ := mergeStepQ_map t acc [] false
    rw [List.map_nil] at h1 h2
    show (if (acc.foldl (mergeStepQ t) ([], false)).2 then
        mergeTermsQ.go rest (acc.foldl (mergeStepQ t) ([], false)).1.reverse
      else mergeTermsQ.go rest (t :: acc)).map toRealTerm = _
    rw [List.map_cons, mergeTerms_go_cons, ← h2]
    by_cases hf : (List.foldl (mergeStepQ t) ([], false) acc).2 = true
    · rw [ite_eq_left hf, ite_eq_left hf, ih, List.map_reverse, h1]
    · rw [ite_eq_right hf, ite_eq_right hf, ih, List.map_cons]

/-- **The rational merge is the real merge.** -/
theorem mergeTermsQ_map (ts : List (ParityTermQ n)) :
    (mergeTermsQ ts).map toRealTerm = mergeTerms (ts.map toRealTerm) := by
  rw [mergeTerms_eq_go]
  exact mergeTermsQ_go_map ts []

/-! ## Emission, over rational angles

The ladder is the real pass's `cnotLadder`; only its middle differs, and
`RzQGates.rzqGates_unitary` says the two middles are the same unitary. -/

/-- The two circuit-unitary functions agree. -/
theorem circuitUnitary_val (c : Circuit n) :
    (RoutingPerm.circuitUnitary c).val = circuitUnitaryN c := by
  induction c with
  | empty => rfl
  | gate g c ih =>
    show (RoutingPerm.circuitUnitary c).val * _ = _
    rw [ih]; rfl
  | seq a b iha ihb =>
    show (RoutingPerm.circuitUnitary b).val * (RoutingPerm.circuitUnitary a).val = _
    rw [iha, ihb]; rfl

/-- The ladder for a term. The rotation is emitted as `Z`/`S`/`T` when the angle
    is a whole number of quarter turns, and as `Gate.RzQ` otherwise, so the
    ladder is total. -/
def cnotLadderQ (q : Fin n) (l : List (Fin n)) (a : AngleQ) : List (Gate n) :=
  l.map (fun r => Gate.CNOT r q) ++ rzqGatesTotal q a
    ++ l.reverse.map (fun r => Gate.CNOT r q)

/-- **The rational ladder is the real ladder.** -/
theorem cnotLadderQ_circuitUnitary (q : Fin n) (l : List (Fin n)) (a : AngleQ) :
    RoutingPerm.circuitUnitary (Circuit.ofList (cnotLadderQ q l a))
      = RoutingPerm.circuitUnitary (Circuit.ofList (cnotLadder q l (AngleQ.toReal a))) := by
  rw [cnotLadderQ, cnotLadder, circuitUnitary_ofList_append, circuitUnitary_ofList_append,
    circuitUnitary_ofList_append, circuitUnitary_ofList_append]
  congr 2
  apply Subtype.ext
  rw [circuitUnitary_val, circuitUnitary_val]
  exact rzqGatesTotal_unitary q a

/-- The gates a term becomes. -/
def termToGatesQ (t : ParityTermQ n) : List (Gate n) :=
  match t.parity with
  | q :: rest => cnotLadderQ q rest t.angle
  | [] => []

theorem termToGatesQ_circuitUnitary (t : ParityTermQ n) :
    RoutingPerm.circuitUnitary (Circuit.ofList (termToGatesQ t))
      = RoutingPerm.circuitUnitary (Circuit.ofList (termToGates (toRealTerm t))) := by
  rw [termToGatesQ, termToGates]
  match hp : t.parity with
  | [] =>
    rw [show (toRealTerm t).parity = t.parity from rfl, hp]
  | q :: rest =>
    rw [show (toRealTerm t).parity = t.parity from rfl, hp]
    exact cnotLadderQ_circuitUnitary q rest t.angle

/-- The gates a term list becomes. -/
def termsToGatesQ : List (ParityTermQ n) → List (Gate n)
  | [] => []
  | t :: ts => termToGatesQ t ++ termsToGatesQ ts

theorem termsToGatesQ_circuitUnitary : ∀ ts : List (ParityTermQ n),
    RoutingPerm.circuitUnitary (Circuit.ofList (termsToGatesQ ts))
      = RoutingPerm.circuitUnitary
          (Circuit.ofList ((ts.map toRealTerm).flatMap termToGates)) := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [termsToGatesQ, List.map_cons, List.flatMap_cons,
      circuitUnitary_ofList_append, circuitUnitary_ofList_append,
      ih, termToGatesQ_circuitUnitary t]

/-- Resynthesis, over rational angles. -/
def resynthesizeQ (pp : PhasePolynomialQ n) : List (Gate n) :=
  termsToGatesQ pp.terms ++ pp.cnots.map (fun p => Gate.CNOT p.1 p.2)

theorem resynthesizeQ_circuitUnitary (pp : PhasePolynomialQ n) :
    RoutingPerm.circuitUnitary (Circuit.ofList (resynthesizeQ pp))
      = RoutingPerm.circuitUnitary (Circuit.ofList (resynthesizeCircuit (toRealPP pp))) := by
  rw [resynthesizeQ, resynthesizeCircuit, circuitUnitary_ofList_append,
    circuitUnitary_ofList_append, termsToGatesQ_circuitUnitary]
  rfl

/-- Every gate this pass reads, the real pass reads. -/
theorem isPhasePolyGate_of_isPolyGateQ {g : Gate n} (h : isPolyGateQ g = true) :
    isPhasePolyGate g = true := by
  match g, h with
  | .T _, _ => rfl
  | .Tdg _, _ => rfl
  | .S _, _ => rfl
  | .Z _, _ => rfl
  | .RzQ _ _, _ => rfl
  | .CNOT _ _, _ => rfl

/-! ## The pass -/

/-- **The phase-polynomial pass on a gate list, over rational angles.** Total:
    an angle outside the quarter-turn set is emitted as `Gate.RzQ` rather than
    declining. -/
def phasePolyOptQ (gs : List (Gate n)) : List (Gate n) :=
  resynthesizeQ ⟨mergeTermsQ (extractQ gs).terms, (extractQ gs).cnots⟩

/-- **The pass preserves the segment's unitary.** -/
theorem phasePolyOptQ_circuitUnitary {gs : List (Gate n)}
    (hgs : ∀ g ∈ gs, isPolyGateQ g = true) :
    (RoutingPerm.circuitUnitary (Circuit.ofList (phasePolyOptQ gs))).val
      = (RoutingPerm.circuitUnitary (Circuit.ofList gs)).val := by
  have hpp : toRealPP ⟨mergeTermsQ (extractQ gs).terms, (extractQ gs).cnots⟩
      = ⟨mergeTerms (extractPhasePolynomial gs).terms,
          (extractPhasePolynomial gs).cnots⟩ := by
    have he := toRealPP_extractQ gs hgs
    show (PhasePolynomial.mk ((mergeTermsQ (extractQ gs).terms).map toRealTerm)
      (extractQ gs).cnots) = _
    rw [mergeTermsQ_map]
    congr 1
    · rw [show ((extractQ gs).terms.map toRealTerm) = (extractPhasePolynomial gs).terms from by
        rw [← he]; rfl]
    · rw [show (extractQ gs).cnots = (extractPhasePolynomial gs).cnots from by
        rw [← he]; rfl]
  have hwf : ∀ t ∈ (PhasePolynomial.mk (mergeTerms (extractPhasePolynomial gs).terms)
      (extractPhasePolynomial gs).cnots : PhasePolynomial n).terms, TermWF t := by
    intro t ht
    refine termWF_of_sorted ?_
    refine mergeTerms_parity (fun p => p.Pairwise (· < ·)) _ ?_ t ht
    intro u hu
    exact extractPhasePolynomial_terms_pairwise gs
      (fun g hg => isPhasePolyGate_of_isPolyGateQ (hgs g hg)) u hu
  rw [phasePolyOptQ, resynthesizeQ_circuitUnitary, hpp, resynthesizeCircuit_circuitUnitary _ hwf]
  show netU _ * termsU (mergeTerms (extractPhasePolynomial gs).terms) = _
  rw [termsU_mergeTerms]
  exact extractPhasePolynomial_ppUnitary gs
    (fun g hg => isPhasePolyGate_of_isPolyGateQ (hgs g hg))

/-- **And therefore the segment's channel.** -/
theorem unitaryDenote_phasePolyOptQ {gs : List (Gate n)}
    (hgs : ∀ g ∈ gs, isPolyGateQ g = true) :
    unitaryDenote (Circuit.ofList (phasePolyOptQ gs)) = unitaryDenote (Circuit.ofList gs) := by
  rw [RoutingPerm.unitaryDenote_eq_channel, RoutingPerm.unitaryDenote_eq_channel]
  congr 1
  exact Subtype.ext (phasePolyOptQ_circuitUnitary hgs)

/-! ## Segment by segment -/

/-- Run the pass on each maximal run of gates it can read, leaving the rest. -/
def optimizeSegmentsQ : ℕ → List (Gate n) → List (Gate n)
  | 0, gs => gs
  | fuel + 1, gs =>
    let pfx := gs.takeWhile isPolyGateQ
    let sfx := gs.dropWhile isPolyGateQ
    let opt := phasePolyOptQ pfx
    match sfx with
    | [] => opt
    | g :: rest => opt ++ g :: optimizeSegmentsQ fuel rest

theorem mem_takeWhile_isPolyGateQ :
    ∀ (gs : List (Gate n)) {g : Gate n},
      g ∈ gs.takeWhile isPolyGateQ → isPolyGateQ g = true := by
  intro gs
  induction gs with
  | nil => intro g hg; exact absurd hg (by simp)
  | cons a as ih =>
    intro g hg
    rw [List.takeWhile_cons] at hg
    split at hg
    · next ha =>
      rcases List.mem_cons.1 hg with rfl | hg'
      · exact ha
      · exact ih hg'
    · exact absurd hg (by simp)

theorem optimizeSegmentsQ_circuitUnitary (fuel : ℕ) (gs : List (Gate n)) :
    RoutingPerm.circuitUnitary (Circuit.ofList (optimizeSegmentsQ fuel gs))
      = RoutingPerm.circuitUnitary (Circuit.ofList gs) := by
  induction fuel generalizing gs with
  | zero => rfl
  | succ fuel ih =>
    have hseg : RoutingPerm.circuitUnitary
          (Circuit.ofList (phasePolyOptQ (gs.takeWhile isPolyGateQ)))
        = RoutingPerm.circuitUnitary (Circuit.ofList (gs.takeWhile isPolyGateQ)) :=
      Subtype.ext
        (phasePolyOptQ_circuitUnitary (fun g hg => mem_takeWhile_isPolyGateQ gs hg))
    show RoutingPerm.circuitUnitary (Circuit.ofList
        (match gs.dropWhile isPolyGateQ with
          | [] => phasePolyOptQ (gs.takeWhile isPolyGateQ)
          | g :: rest => phasePolyOptQ (gs.takeWhile isPolyGateQ)
              ++ g :: optimizeSegmentsQ fuel rest)) = _
    cases hsfx : gs.dropWhile isPolyGateQ with
    | nil =>
      rw [hseg]
      conv_rhs => rw [show gs = gs.takeWhile isPolyGateQ ++ gs.dropWhile isPolyGateQ from
        (List.takeWhile_append_dropWhile ..).symm, hsfx, List.append_nil]
    | cons g rest =>
      rw [circuitUnitary_ofList_append, hseg]
      show _ * _ = _
      conv_rhs => rw [show gs = gs.takeWhile isPolyGateQ ++ gs.dropWhile isPolyGateQ from
        (List.takeWhile_append_dropWhile ..).symm, hsfx]
      rw [circuitUnitary_ofList_append]
      congr 1
      show RoutingPerm.circuitUnitary (Circuit.ofList (g :: optimizeSegmentsQ fuel rest))
        = RoutingPerm.circuitUnitary (Circuit.ofList (g :: rest))
      show RoutingPerm.circuitUnitary (Circuit.ofList (optimizeSegmentsQ fuel rest)) * _
        = RoutingPerm.circuitUnitary (Circuit.ofList rest) * _
      rw [ih rest]

/-! ## Folding phases across Hadamards

`optimizeSegmentsQ` merges two rotations only inside one run of `CNOT`s and
rotations. `foldPhases` merges across the gates that end a run. Each rotation
is carried backwards through the gates before it as the phase diagonal of a
parity: a `CNOT` transforms the parity (`cnot_mul_phaseDiag`), a rotation
commutes with it (`phaseDiag_comm`), and any other gate commutes with it when
the gate's wires lie outside the parity (`gateEmbedding_comm_phaseDiag`). When
the walk reaches an earlier rotation whose wire is the parity, the two angles
merge there. An `H` on a wire outside the parity is passed, so rotations of
equal parity in different Hadamard-separated regions meet: this is the phase
folding of Amy, Maslov and Mosca, with the circuit kept in place and only the
angles moved. -/

/-- The unitary of a gate list stored most recent first. -/
noncomputable def revU (acc : List (Gate n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (RoutingPerm.circuitUnitary (Circuit.ofList acc.reverse)).val

theorem revU_nil : revU ([] : List (Gate n)) = 1 := rfl

theorem revU_cons (g : Gate n) (acc : List (Gate n)) :
    revU (g :: acc) = gateEmbedding g * revU acc := by
  rw [revU, List.reverse_cons, circuitUnitary_ofList_append, circuitUnitary_ofList_single]
  rfl

/-- The phase diagonal of the empty parity is the identity. -/
theorem phaseDiag_of_forall_false {p : PhasePolynomial.Parity n} (hp : ∀ i, p i = false)
    (θ : ℝ) : phaseDiag p θ = 1 := by
  have h0 : ∀ x : ℕ, parityForm p x = 0 := fun x => by simp [parityForm, hp]
  simp only [phaseDiag, h0, ZMod.val_zero, Nat.cast_zero, mul_zero, Complex.exp_zero]
  exact Matrix.diagonal_one

/-- `CNOT` conjugation of parities is an involution. -/
theorem cnotParity_cnotParity {c t : Fin n} (hct : c ≠ t) (p : PhasePolynomial.Parity n) :
    cnotParity (cnotParity p c t) c t = p := by
  funext i
  by_cases hi : i = c
  · subst hi
    simp [cnotParity, Ne.symm hct]
  · simp [cnotParity, hi]

/-- A gate commutes with the unitary of a gate list whose gates all act on
    wires disjoint from its own. -/
theorem gateEmbedding_comm_ofList (g : Gate n) : ∀ L : List (Gate n),
    (∀ g' ∈ L, disjointQubits g g' = true) →
    gateEmbedding g * (RoutingPerm.circuitUnitary (Circuit.ofList L)).val
      = (RoutingPerm.circuitUnitary (Circuit.ofList L)).val * gateEmbedding g := by
  intro L
  induction L with
  | nil =>
    intro _
    show gateEmbedding g * 1 = 1 * gateEmbedding g
    rw [Matrix.mul_one, Matrix.one_mul]
  | cons g' L ih =>
    intro hL
    rw [show g' :: L = [g'] ++ L from rfl, circuitUnitary_ofList_append,
      circuitUnitary_ofList_single]
    show gateEmbedding g * ((RoutingPerm.circuitUnitary (Circuit.ofList L)).val * gateEmbedding g')
      = ((RoutingPerm.circuitUnitary (Circuit.ofList L)).val * gateEmbedding g') * gateEmbedding g
    rw [← mul_assoc, ih (fun h hh => hL h (List.mem_cons_of_mem _ hh)), mul_assoc,
      gateEmbedding_disjoint_comm (hL g' List.mem_cons_self), ← mul_assoc]

/-- **A gate on wires outside a parity commutes with its phase diagonal.** The
    diagonal is the unitary of a `CNOT` ladder on the parity's wires
    (`cnotLadder_circuitUnitary`), every gate of which is disjoint from the
    gate. -/
theorem gateEmbedding_comm_phaseDiag {g : Gate n} {p : PhasePolynomial.Parity n}
    (hg : (targetQubits g).all (fun q => !p q) = true) (θ : ℝ) :
    gateEmbedding g * phaseDiag p θ = phaseDiag p θ * gateEmbedding g := by
  have hoff : ∀ x ∈ targetQubits g, p x = false := by
    intro x hx
    simpa using List.all_eq_true.1 hg x hx
  have hmem : ∀ i, p i = true ↔ i ∈ (List.finRange n).filter (fun i => p i) := by
    intro i
    simp [List.mem_filter]
  have hnd : ((List.finRange n).filter (fun i => p i)).Nodup := (List.nodup_finRange n).filter _
  cases hl : (List.finRange n).filter (fun i => p i) with
  | nil =>
    have hp : ∀ i, p i = false := by
      intro i
      cases h : p i
      · rfl
      · have := (hmem i).1 h
        rw [hl] at this
        exact absurd this (List.not_mem_nil)
    rw [phaseDiag_of_forall_false hp, Matrix.mul_one, Matrix.one_mul]
  | cons q rest =>
    rw [hl] at hmem hnd
    have hq : ∀ r ∈ rest, r ≠ q := fun r hr hrq => (List.nodup_cons.1 hnd).1 (hrq ▸ hr)
    have hpar : p = ladderParity q rest := by
      funext i
      rw [ladderParity_apply q rest hq (List.nodup_cons.1 hnd).2 i, Bool.eq_iff_iff, hmem i]
      simp [List.mem_cons]
    rw [hpar, ← cnotLadder_circuitUnitary q θ rest hq]
    apply gateEmbedding_comm_ofList
    intro g' hg'
    have hw : ∀ y ∈ targetQubits g', y ∈ q :: rest := by
      simp only [cnotLadder, List.mem_append, List.mem_map, List.mem_singleton,
        List.mem_reverse] at hg'
      rcases hg' with (⟨r, hr, rfl⟩ | rfl) | ⟨r, hr, rfl⟩ <;> intro y hy <;>
        simp only [targetQubits, List.mem_cons, List.not_mem_nil,
          or_false] at hy <;> rcases hy with rfl | rfl <;> simp_all
    rw [disjointQubits, List.all_eq_true]
    intro x hx
    have hpx := hoff x hx
    rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro hx'
    have := (hmem x).2 (hw x hx')
    rw [hpx] at this
    exact Bool.false_ne_true this

/-- The wire of a diagonal rotation gate. -/
def rotWire : Gate n → Option (Fin n)
  | .T i | .Tdg i | .S i | .Z i | .Rz i _ | .RzQ i _ => some i
  | _ => none

/-- A diagonal rotation gate is a phase diagonal of the singleton parity at its
    wire. -/
theorem gateEmbedding_of_rotWire {g : Gate n} {q : Fin n} (h : rotWire g = some q) :
    ∃ θ, gateEmbedding g = phaseDiag (singletonParity q) θ := by
  cases g <;> simp only [rotWire, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨_, (isRzGate_gateEmbedding rfl).trans (rz_embed_eq_phaseDiag _ _)⟩

/-- The control and target of a `CNOT` on two distinct wires. -/
def cnotPair : Gate n → Option (Fin n × Fin n)
  | .CNOT c t => if c = t then none else some (c, t)
  | _ => none

theorem cnotPair_spec {g : Gate n} {c t : Fin n} (h : cnotPair g = some (c, t)) :
    ∃ hct : c ≠ t, gateEmbedding g = embedGate2 n c t cnot hct := by
  cases g <;> simp only [cnotPair, reduceCtorEq] at h
  next c' t' =>
    split at h
    · exact absurd h (by simp)
    · next hne =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hne, gateEmbedding_cnot_ne hne⟩

/-- Whether the parity `p` is exactly the wire `q`. -/
def isSingletonAt (p : PhasePolynomial.Parity n) (q : Fin n) : Bool :=
  (List.finRange n).all fun i => p i == decide (i = q)

theorem eq_singletonParity {p : PhasePolynomial.Parity n} {q : Fin n}
    (h : isSingletonAt p q = true) : p = singletonParity q := by
  funext i
  simpa [singletonParity] using List.all_eq_true.1 h i (List.mem_finRange i)

/-- **Carry a rotation by `a` on the parity `p` backwards through a gate list
    stored most recent first**, and merge it into the first rotation it meets
    whose wire is the parity. `none` when it meets a gate it cannot pass. -/
def absorb (p : PhasePolynomial.Parity n) (a : AngleQ) :
    List (Gate n) → Option (List (Gate n))
  | [] => none
  | g :: rest =>
    match isRzGateQ g with
    | some (q, b) =>
      if isSingletonAt p q then some (Gate.RzQ q (PiLin.ofPi (b + a)) :: rest)
      else (absorb p a rest).map (g :: ·)
    | none =>
      if (rotWire g).isSome then (absorb p a rest).map (g :: ·)
      else
        match cnotPair g with
        | some (c, t) => (absorb (cnotParity p c t) a rest).map (g :: ·)
        | none =>
          if (targetQubits g).all (fun q => !p q) then (absorb p a rest).map (g :: ·)
          else none

/-- **Absorbing multiplies by the phase diagonal.** -/
theorem revU_absorb : ∀ (acc : List (Gate n)) (p : PhasePolynomial.Parity n) (a : AngleQ)
    (acc' : List (Gate n)), absorb p a acc = some acc' →
      revU acc' = phaseDiag p (AngleQ.toReal a) * revU acc := by
  intro acc
  induction acc with
  | nil => intro p a acc' h; simp [absorb] at h
  | cons g rest ih =>
    intro p a acc' h
    have hpass : ∀ (r : List (Gate n)), absorb p a rest = some r →
        acc' = g :: r →
        gateEmbedding g * phaseDiag p (AngleQ.toReal a)
          = phaseDiag p (AngleQ.toReal a) * gateEmbedding g →
        revU acc' = phaseDiag p (AngleQ.toReal a) * revU (g :: rest) := by
      intro r hr hacc hcomm
      subst hacc
      rw [revU_cons, revU_cons, ih p a r hr, ← mul_assoc, hcomm, mul_assoc]
    simp only [absorb] at h
    split at h
    · next q b hrz =>
      have hg : gateEmbedding g = phaseDiag (singletonParity q) (AngleQ.toReal b) := by
        rw [isRzGate_gateEmbedding (isRzGate_of_isRzGateQ hrz), rz_embed_eq_phaseDiag]
      split at h
      · next hs =>
        rw [eq_singletonParity hs]
        simp only [Option.some.injEq] at h
        subst h
        rw [revU_cons, revU_cons, hg, ← mul_assoc, phaseDiag_mul]
        rw [show gateEmbedding (Gate.RzQ q (PiLin.ofPi (b + a)))
            = embedGate1 n q (rzGate (AngleQ.toReal (b + a))) from
              congrArg (fun x => embedGate1 n q (rzGate x)) (PiLin.toReal_ofPi_eq_qasm (b + a)),
          rz_embed_eq_phaseDiag, AngleQ.toReal_add, add_comm]
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hpass r hr rfl (by rw [hg, phaseDiag_comm])
    · split at h
      · next hrot =>
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hrot
        obtain ⟨θ, hθ⟩ := gateEmbedding_of_rotWire hq
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hpass r hr rfl (by rw [hθ, phaseDiag_comm])
      · split at h
        · next c t hcp =>
          obtain ⟨hct, hC⟩ := cnotPair_spec hcp
          obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
          rw [revU_cons, revU_cons, ih _ a r hr, hC, ← mul_assoc, cnot_mul_phaseDiag hct,
            cnotParity_cnotParity hct, mul_assoc]
        · split at h
          · next hdis =>
            obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
            exact hpass r hr rfl (gateEmbedding_comm_phaseDiag hdis _)
          · simp at h

/-- The parity whose wire set is the set bits of `r`. -/
def bitsParity (r : ℕ) : PhasePolynomial.Parity n := fun i => r.testBit i.val

/-- `cnotParity` on the bit-set representation: the control bit is flipped
    when the target bit is set. -/
def cnotBits (r : ℕ) (c t : Fin n) : ℕ :=
  if r.testBit t.val then r ^^^ 2 ^ c.val else r

theorem bitsParity_cnotBits (r : ℕ) (c t : Fin n) :
    bitsParity (cnotBits r c t) = cnotParity (bitsParity r) c t := by
  funext i
  simp only [bitsParity, cnotBits, cnotParity]
  by_cases hic : i = c
  · subst hic
    split <;> simp_all [Nat.testBit_xor]
  · rw [ite_eq_right hic]
    have hv : c.val ≠ i.val := fun h => hic (Fin.ext h).symm
    split <;> simp [Nat.testBit_xor, hv]

theorem bitsParity_two_pow (q : Fin n) : bitsParity (2 ^ q.val) = singletonParity q := by
  funext i
  simp only [bitsParity, singletonParity, Nat.testBit_two_pow]
  exact decide_eq_decide.2 ⟨fun h => (Fin.ext h).symm, fun h => (congrArg Fin.val h).symm⟩

/-- `absorb` with the parity carried as a bit set: each step reads a bit
    rather than evaluating a chain of `cnotParity` closures, whose cost doubles
    with every `CNOT` passed whose control is read. -/
def absorbBits (r : ℕ) (a : AngleQ) : List (Gate n) → Option (List (Gate n))
  | [] => none
  | g :: rest =>
    match isRzGateQ g with
    | some (q, b) =>
      if isSingletonAt (bitsParity r) q then some (Gate.RzQ q (PiLin.ofPi (b + a)) :: rest)
      else (absorbBits r a rest).map (g :: ·)
    | none =>
      if (rotWire g).isSome then (absorbBits r a rest).map (g :: ·)
      else
        match cnotPair g with
        | some (c, t) => (absorbBits (cnotBits r c t) a rest).map (g :: ·)
        | none =>
          if (targetQubits g).all (fun q => !bitsParity r q) then
            (absorbBits r a rest).map (g :: ·)
          else none

/-- **The bit-set walk is `absorb`.** -/
theorem absorbBits_eq : ∀ (acc : List (Gate n)) (r : ℕ) (a : AngleQ),
    absorbBits r a acc = absorb (bitsParity r) a acc := by
  intro acc
  induction acc with
  | nil => intro r a; rfl
  | cons g rest ih =>
    intro r a
    simp only [absorbBits, absorb, ih, bitsParity_cnotBits]

/-- One step of the fold: a rotation is absorbed into an earlier one of the
    same parity when the walk finds one, and kept otherwise. -/
def foldStep (acc : List (Gate n)) (g : Gate n) : List (Gate n) :=
  match isRzGateQ g with
  | some (q, a) => (absorbBits (2 ^ q.val) a acc).getD (g :: acc)
  | none => g :: acc

theorem revU_foldStep (acc : List (Gate n)) (g : Gate n) :
    revU (foldStep acc g) = gateEmbedding g * revU acc := by
  unfold foldStep
  split
  · next q a hrz =>
    rw [absorbBits_eq, bitsParity_two_pow]
    cases ha : absorb (singletonParity q) a acc with
    | none => exact revU_cons g acc
    | some acc' =>
      rw [Option.getD_some, revU_absorb acc _ a acc' ha,
        isRzGate_gateEmbedding (isRzGate_of_isRzGateQ hrz), rz_embed_eq_phaseDiag]
  · exact revU_cons g acc

/-- **Phase folding on a gate list.** Every rotation is carried backwards to the
    earliest rotation of the same parity it can reach, and merged there. -/
def foldPhases (gs : List (Gate n)) : List (Gate n) :=
  (gs.foldl foldStep []).reverse

theorem revU_foldl_foldStep : ∀ (gs acc : List (Gate n)),
    revU (gs.foldl foldStep acc)
      = (RoutingPerm.circuitUnitary (Circuit.ofList gs)).val * revU acc := by
  intro gs
  induction gs with
  | nil => intro acc; show revU acc = 1 * revU acc; rw [Matrix.one_mul]
  | cons g gs ih =>
    intro acc
    rw [List.foldl_cons, ih, revU_foldStep, show g :: gs = [g] ++ gs from rfl,
      circuitUnitary_ofList_append, circuitUnitary_ofList_single]
    show _ = (RoutingPerm.circuitUnitary (Circuit.ofList gs)).val * gateEmbedding g * revU acc
    rw [mul_assoc]

/-- **Phase folding preserves the unitary.** -/
theorem foldPhases_circuitUnitary (gs : List (Gate n)) :
    RoutingPerm.circuitUnitary (Circuit.ofList (foldPhases gs))
      = RoutingPerm.circuitUnitary (Circuit.ofList gs) := by
  apply Subtype.ext
  have h := revU_foldl_foldStep gs []
  rw [revU_nil, Matrix.mul_one] at h
  rw [← h, revU, foldPhases]

/-- The gates a rational rotation becomes: `Z`/`S`/`T` when its angle `b·π` is
    a whole number of quarter turns, the rotation itself otherwise. An `RzQ`
    angle `a + b·π` with `a ≠ 0`, and every other gate, is kept. -/
def emitRotQ : Gate n → List (Gate n)
  | .RzQ q a => if a.a = 0 then rzqGatesTotal q a.b else [.RzQ q a]
  | g => [g]

theorem emitRotQ_circuitUnitary (g : Gate n) :
    RoutingPerm.circuitUnitary (Circuit.ofList (emitRotQ g))
      = RoutingPerm.circuitUnitary (Circuit.ofList [g]) := by
  cases g with
  | RzQ q a =>
    by_cases ha : a.a = 0
    · simp only [emitRotQ, ha, ite_true]
      apply Subtype.ext
      rw [circuitUnitary_val, circuitUnitary_val, rzqGatesTotal_unitary q a.b,
        show AngleQ.toReal a.b = PiLin.toReal a by simp [PiLin.toReal, ha, QasmAngle.toReal]]
      rfl
    · simp only [emitRotQ, ha, ite_false]
  | _ => rfl

/-- The rotations of a gate list, emitted as gates. -/
def emitRotsQ : List (Gate n) → List (Gate n)
  | [] => []
  | g :: gs => emitRotQ g ++ emitRotsQ gs

theorem emitRotsQ_circuitUnitary : ∀ gs : List (Gate n),
    RoutingPerm.circuitUnitary (Circuit.ofList (emitRotsQ gs))
      = RoutingPerm.circuitUnitary (Circuit.ofList gs)
  | [] => rfl
  | g :: gs => by
    rw [emitRotsQ, circuitUnitary_ofList_append, emitRotsQ_circuitUnitary gs,
      emitRotQ_circuitUnitary, ← circuitUnitary_ofList_append]
    rfl

/-- **The phase-polynomial pass on a circuit.** Phase folding across the whole
    gate list, each merged rotation emitted as `Z`/`S`/`T` gates. -/
def phasePolyQPass (c : Circuit n) : Circuit n :=
  Circuit.ofList (emitRotsQ (foldPhases (QCircuit.circuitToList c)))

/-- **It preserves the unitary-channel semantics.** -/
theorem phasePolyQPass_unitaryCorrect :
    UnitaryCorrectQ (phasePolyQPass : Circuit n → Circuit n) := by
  intro c
  show unitaryDenote c = unitaryDenote (Circuit.ofList (emitRotsQ _))
  rw [RoutingPerm.unitaryDenote_eq_channel, RoutingPerm.unitaryDenote_eq_channel,
    emitRotsQ_circuitUnitary, foldPhases_circuitUnitary]
  exact congrArg _ (MatrixSound.circuitUnitary_ofList_circuitToList c).symm

/-! ## Floating first

`optimizeSegmentsQ` cuts at every gate it cannot read, so two rotations an `H`
separates never meet even when the `H` is on a wire neither touches.
`GateFloat.floatPoly` pulls readable gates earlier past unreadable ones on
disjoint wires, which gathers them into fewer, longer runs before the pass
looks. -/

/-- **The pass, with the readable gates floated together first.** -/
def phasePolyQFloatPass (rounds : ℕ) (c : Circuit n) : Circuit n :=
  let gs := GateFloat.floatPoly isPolyGateQ rounds (QCircuit.circuitToList c)
  Circuit.ofList (optimizeSegmentsQ gs.length gs)

/-- **It preserves the unitary-channel semantics.** -/
theorem phasePolyQFloatPass_unitaryCorrect (rounds : ℕ) :
    UnitaryCorrectQ (phasePolyQFloatPass rounds : Circuit n → Circuit n) := by
  intro c
  have hlast : unitaryDenote (Circuit.ofList (QCircuit.circuitToList c))
      = unitaryDenote c := by
    rw [RoutingPerm.unitaryDenote_eq_channel
        (Circuit.ofList (QCircuit.circuitToList c)),
      RoutingPerm.unitaryDenote_eq_channel c, MatrixSound.circuitUnitary_ofList_circuitToList]
  show unitaryDenote c = unitaryDenote (Circuit.ofList (optimizeSegmentsQ _ _))
  rw [RoutingPerm.unitaryDenote_eq_channel (Circuit.ofList (optimizeSegmentsQ _ _)),
    optimizeSegmentsQ_circuitUnitary, ← RoutingPerm.unitaryDenote_eq_channel,
    GateFloat.unitaryDenote_floatPoly, hlast]

/-! ## The pass reads and emits an angle no gate names

`Gate.Rz` carries a real, so the zero test does not reduce and the emitter has
nothing to write: that is why this pass existed beside the real one rather than
as it. With `Gate.RzQ` the angle is rational on both sides, the pass reads it,
and `rzqGatesTotal` always has something to emit — so nothing here declines. -/

/-- Two rotations by an eighth of a turn. Neither is a gate constructor and
    their sum is `T`. -/
def eighthPair : List (Gate 1) :=
  [Gate.RzQ (0 : Fin 1) (1 / 8), Gate.RzQ (0 : Fin 1) (1 / 8)]

#guard eighthPair.all isPolyGateQ

-- The pair merges to a single gate, and that gate is a `T`.
#guard (phasePolyOptQ eighthPair).length = 1
#guard TCountOpt.tCount (Circuit.ofList (phasePolyOptQ eighthPair)) = 1

-- A pair that cancels emits nothing.
#guard (phasePolyOptQ
  [Gate.RzQ (0 : Fin 1) (1 / 8), Gate.RzQ (0 : Fin 1) (-(1 / 8))]).length = 0

-- One that lands off the quarter-turn set is emitted as the rotation, which is
-- not a `T`.
#guard (phasePolyOptQ [Gate.RzQ (0 : Fin 1) (1 / 8)]).length = 1
#guard TCountOpt.tCount (Circuit.ofList (phasePolyOptQ [Gate.RzQ (0 : Fin 1) (1 / 8)])) = 0

end CatCrypt.Quantum.Optimization.PhasePolyQ
