/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtract
public import CatCrypt.Quantum.ZXFrontPhase
public import CatCrypt.Quantum.ZXFrontEdge
public import CatCrypt.Quantum.ControlledProjections

/-!
# Soundness of the single-spider extraction steps

Each of `unfuseAt`, `wirePhaseAt`, `uncrossAt` and `frontEdgeAt` answers
`some (gs, g')` only when the graph has the shape its denotation lemma
(`graphDenote_unfuse`, `graphDenote_frontPhase`, `graphDenote_uncross`,
`graphDenote_removeEdge_eq`) describes, and then `graphDenote g.toZXGraph` is
`circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph` up to a
nonzero scalar. The proofs decode the step's checks into the lemma's
hypotheses, identify the residue rewrite's image under `toZXGraph` with the
real-phase rewrite, and evaluate the emitted gate list.

## Main results

* `unfuseAt_sound`, `wirePhaseAt_sound`, `uncrossAt_sound`, `frontEdgeAt_sound`
  — the four step soundness statements.
* `toZXGraph_unfuseR`, `toZXGraph_zeroPhaseR`, `toZXGraph_uncrossR`,
  `toZXGraph_removeEdgeR` — the residue rewrites commute with `toZXGraph`.
* `peelGates_unitary`, `wireGates_unitary`, `crossGates_unitary`,
  `edgeGates_unitary` — the matrices of the emitted gate lists.
* `embedGate2_crossGate`, `embedGate2_hhGate` — `Builder.crossGate` and `hhGate`
  on two wires as products of `H` and `CZ` embeddings.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.ZXBridge
open CatCrypt.Quantum.ZXCalculus
open CatCrypt.Quantum.Programs.Qubit (hadamard)

variable {n : ℕ}

/-! ## The residue rewrites under `toZXGraph` -/

/-- Two graphs with the same interior count, phases and adjacency are equal. -/
lemma mk_eq {m k N : ℕ} {p p' : Fin N → ℝ}
    {a a' : Fin (m + k + N) → Fin (m + k + N) → Bool}
    {s : ∀ i j, a i j = a j i} {s' : ∀ i j, a' i j = a' j i}
    {r : ∀ i, a i i = false} {r' : ∀ i, a' i i = false}
    (hp : p = p') (ha : a = a') :
    ZXGraph.mk N p a s r = ZXGraph.mk N p' a' s' r' := by
  subst hp; subst ha; rfl

/-- `outIdx` and `outV` name the same vertex. -/
lemma outIdx_eq_outV (g : ResGraph n n) (q : Fin n) : outIdx g q = outV g.toZXGraph q := rfl

lemma toZXGraph_unfuseR (g : ResGraph n n) (q : Fin n) (f w : Fin (n + n + g.numInterior)) :
    (unfuseR g q f w).toZXGraph = unfuse g.toZXGraph q f w := by
  refine mk_eq (funext fun i => ?_) rfl
  show phaseOfResidue (if n + n + i.val = f.val then 0 else g.phase i)
    = if n + n + i.val = f.val then 0 else phaseOfResidue (g.phase i)
  split_ifs <;> rfl

lemma toZXGraph_zeroPhaseR (g : ResGraph n n) (v : Fin (n + n + g.numInterior)) :
    (zeroPhaseR g v.val).toZXGraph = zeroPhase g.toZXGraph v := by
  refine mk_eq (funext fun i => ?_) rfl
  show phaseOfResidue (if n + n + i.val = v.val then 0 else g.phase i)
    = if n + n + i.val = v.val then 0 else phaseOfResidue (g.phase i)
  split_ifs <;> rfl

lemma toZXGraph_uncrossR (g : ResGraph n n) (c t : Fin n)
    (fc ft wc wt : Fin (n + n + g.numInterior)) :
    (uncrossR g c t fc ft wc wt).toZXGraph = uncross g.toZXGraph c t fc ft wc wt := by
  refine mk_eq (funext fun i => ?_) rfl
  show phaseOfResidue (if n + n + i.val = fc.val ∨ n + n + i.val = ft.val then 0 else g.phase i)
    = if n + n + i.val = fc.val ∨ n + n + i.val = ft.val then 0 else phaseOfResidue (g.phase i)
  split_ifs <;> rfl

lemma toZXGraph_removeEdgeR (g : ResGraph n n) (u v : Fin (n + n + g.numInterior)) :
    (removeEdgeR g u v).toZXGraph = g.toZXGraph.removeEdge u v :=
  mk_eq rfl rfl

/-! ## Decoding the checks -/

/-- `frontOf g q = some f` says `f` is interior and the output's only neighbour. -/
lemma frontOf_spec (g : ResGraph n n) (q : Fin n) (f : Fin (n + n + g.numInterior))
    (h : frontOf g q = some f) :
    n + n ≤ f.val ∧ ∀ z, g.adj (outIdx g q) z = true ↔ z = f := by
  unfold frontOf at h
  split at h
  · rename_i f' hl
    split at h
    · rename_i hge
      obtain rfl := Option.some.inj h
      refine ⟨hge, fun z => ?_⟩
      rw [← mem_nbrList, hl, List.mem_singleton]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- `otherNbr g q f = some w` says `w` is `f`'s only neighbour other than the
    output of wire `q`. -/
lemma otherNbr_spec (g : ResGraph n n) (q : Fin n) (f w : Fin (n + n + g.numInterior))
    (h : otherNbr g q f = some w) :
    ∀ z, (g.adj f z = true ∧ z ≠ outIdx g q) ↔ z = w := by
  unfold otherNbr at h
  split at h
  · rename_i w' hl
    have e : w' = w := Option.some.inj h
    intro z
    rw [← e, ← List.mem_singleton (a := z) (b := w'), ← hl, List.mem_filter, mem_nbrList,
      bne_iff_ne]
  · exact absurd h (by simp)

/-- The single further neighbour a two-exclusion filter names. -/
lemma filter_two_spec (g : ResGraph n n) (f a b w : Fin (n + n + g.numInterior))
    (hl : (nbrList g f).filter (fun z => z != a && z != b) = [w]) :
    ∀ z, (g.adj f z = true ∧ z ≠ a ∧ z ≠ b) ↔ z = w := by
  intro z
  have hm : z ∈ (nbrList g f).filter (fun z => z != a && z != b) ↔ z = w := by
    rw [hl, List.mem_singleton]
  rw [← hm, List.mem_filter, mem_nbrList, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]

/-- A residue `0` denotes the phase `0`. -/
lemma toZXGraph_phase_eq_zero (g : ResGraph n n) {v : Fin (n + n + g.numInterior)}
    (hv : g.toZXGraph.isInterior v) (h : residueAt g v = 0) :
    g.toZXGraph.phase (interiorIndex g.toZXGraph v hv) = 0 := by
  show phaseOfResidue (g.phase (interiorIndex g.toZXGraph v hv)) = 0
  rw [← residueAt_eq_phase g hv, h]
  rfl

/-! ## The emitted gate lists -/

/-- Appending gate lists multiplies their unitaries, the second on the left. -/
lemma circuitUnitaryN_ofList_append (l₁ l₂ : List (Gate n)) :
    circuitUnitaryN (Circuit.ofList (l₁ ++ l₂)) =
      circuitUnitaryN (Circuit.ofList l₂) * circuitUnitaryN (Circuit.ofList l₁) := by
  induction l₁ with
  | nil => simp [Circuit.ofList, circuitUnitaryN]
  | cons g gs ih =>
    simp only [List.cons_append, Circuit.ofList, circuitUnitaryN, ih, Matrix.mul_assoc]

/-- The rotation at a residue's phase is the rotation at `r · π/4`: the two
    angles differ by a multiple of `2π`. -/
lemma rzGate_phaseOfResidue (r : Fin 8) :
    rzGate (phaseOfResidue r) = rzGate ((r.val : ℝ) * (Real.pi / 4)) := by
  have h := (expPhase_phaseOfResidue r).trans (zeta8_zpow_natCast r.val)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rzGate]
  push_cast at h
  exact h

lemma quarterGates_unitary_residue (q : Fin n) (r : Fin 8) :
    circuitUnitaryN (Circuit.ofList (RzQGates.quarterGates q r.val))
      = embedGate1 n q (rzGate (phaseOfResidue r)) := by
  rw [RzQGates.quarterGates_unitary, rzGate_phaseOfResidue]
  have h8 : ((r.val : ℤ) % 8).toNat = r.val := by omega
  rw [h8]

/-- `peelGates` is `H · Rz` on its wire. -/
lemma peelGates_unitary (q : Fin n) (r : Fin 8) :
    circuitUnitaryN (Circuit.ofList (peelGates q r))
      = embedGate1 n q (hadamard * rzGate (phaseOfResidue r)) := by
  rw [peelGates, circuitUnitaryN_ofList_append, quarterGates_unitary_residue, ← embedGate1_mul]
  simp only [Circuit.ofList, circuitUnitaryN, gateEmbedding, Matrix.one_mul]

/-- `wireGates` is `H · Rz · H` on its wire. -/
lemma wireGates_unitary (q : Fin n) (r : Fin 8) :
    circuitUnitaryN (Circuit.ofList (wireGates q r))
      = embedGate1 n q (hadamard * rzGate (phaseOfResidue r) * hadamard) := by
  rw [wireGates, circuitUnitaryN_ofList_append]
  simp only [Circuit.ofList, circuitUnitaryN, gateEmbedding, Matrix.one_mul,
    quarterGates_unitary_residue, embedGate1_mul, Matrix.mul_assoc]

/-- `crossGates` is `CZ` then `H` on both wires. -/
lemma crossGates_unitary (c t : Fin n) (hct : c ≠ t) :
    circuitUnitaryN (Circuit.ofList (crossGates c t))
      = embedGate1 n c hadamard * embedGate1 n t hadamard * embedGate2 n c t czGate hct := by
  simp only [crossGates, Circuit.ofList, circuitUnitaryN, gateEmbedding, dite_eq_right hct,
    Matrix.one_mul]

lemma embedGate1_hadamard_sq (q : Fin n) :
    embedGate1 n q hadamard * embedGate1 n q hadamard = 1 := by
  rw [embedGate1_mul, hadamard_sq, embedGate1_one]

lemma sqrt_two_inv_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- `Builder.crossGate` on two wires is `(√2)⁻¹ · H ⊗ H · CZ`, the embeddings in
    the order `crossGates` lists them. -/
lemma embedGate2_crossGate (c t : Fin n) (hct : c ≠ t) :
    embedGate2 n c t Builder.crossGate hct
      = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (embedGate1 n c hadamard * embedGate1 n t hadamard * embedGate2 n c t czGate hct) := by
  have h := Builder.hadamards_mul_crossGate n c t hct
  rw [← Matrix.mul_smul, ← h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (embedGate1 n t hadamard) (embedGate1 n t hadamard),
    embedGate1_hadamard_sq, Matrix.one_mul,
    ← Matrix.mul_assoc (embedGate1 n c hadamard) (embedGate1 n c hadamard),
    embedGate1_hadamard_sq, Matrix.one_mul]

/-- `Builder.crossGate` is `(√2)⁻¹ · (H ⊗ H) · CZ` on four dimensions. -/
lemma crossGate_eq_hhGate_mul_czGate :
    Builder.crossGate = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (hhGate * czGate) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Builder.crossGate, hhGate, czGate, ZXDiagram.hadamardMatrix, Matrix.mul_apply,
      Fin.sum_univ_four, Builder.hiBit, Builder.loBit, one_div, Complex.ofReal_inv]

/-- `hhGate` on two wires is the Hadamard of each wire. -/
lemma embedGate2_hhGate (c t : Fin n) (hct : c ≠ t) :
    embedGate2 n c t hhGate hct = embedGate1 n t hadamard * embedGate1 n c hadamard := by
  have h := Builder.hadamards_mul_crossGate n c t hct
  rw [crossGate_eq_hhGate_mul_czGate, embedGate2_smul, ← embedGate2_mul, Matrix.mul_smul,
    Matrix.mul_smul] at h
  have h2 := smul_right_injective (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) sqrt_two_inv_ne_zero h
  have h3 : embedGate1 n t hadamard * (embedGate1 n c hadamard * embedGate2 n c t hhGate hct)
      = 1 := by
    have h4 := congrArg (· * embedGate2 n c t czGate hct) h2
    simp only [Matrix.mul_assoc] at h4
    rwa [embedGate2_mul, czGate_mul_self, embedGate2_one, Matrix.mul_one] at h4
  calc embedGate2 n c t hhGate hct
      = (embedGate1 n t hadamard * (embedGate1 n c hadamard * embedGate2 n c t hhGate hct))
          * embedGate2 n c t hhGate hct := by rw [h3, Matrix.one_mul]
    _ = (embedGate1 n t hadamard * embedGate1 n c hadamard)
          * (embedGate2 n c t hhGate hct * embedGate2 n c t hhGate hct) := by
        simp only [Matrix.mul_assoc]
    _ = embedGate1 n t hadamard * embedGate1 n c hadamard := by
        rw [embedGate2_mul, hhGate_mul_self, embedGate2_one, Matrix.mul_one]

/-- `edgeGates` is `(H ⊗ H) · CZ · (H ⊗ H)` on its two wires. -/
lemma edgeGates_unitary (c t : Fin n) (hct : c ≠ t) :
    circuitUnitaryN (Circuit.ofList (edgeGates c t))
      = embedGate2 n c t (hhGate * czGate * hhGate) hct := by
  simp only [edgeGates, Circuit.ofList, circuitUnitaryN, gateEmbedding, dite_eq_right hct,
    Matrix.one_mul]
  rw [← embedGate2_mul, ← embedGate2_mul, embedGate2_hhGate]
  simp only [Matrix.mul_assoc]

/-! ## The four steps -/

/-- **`unfuseAt` is sound.** -/
theorem unfuseAt_sound (g g' : ResGraph n n) (q : Fin n) (gs : List (Gate n))
    (h : unfuseAt g q = some (gs, g')) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph
      = k • (circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph) := by
  simp only [unfuseAt, bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, w, hw, h⟩ := h
  split at h
  · exact absurd h (by simp)
  · rename_i hne
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hfs := frontOf_spec g q f hf
    have hws := otherNbr_spec g q f w hw
    have hint : g.toZXGraph.isInterior f := hfs.1
    have hout : ∀ z, g.toZXGraph.adj (outV g.toZXGraph q) z = true ↔ z = f := hfs.2
    have hfw : f ≠ w := fun e => hne (Or.inl e.symm)
    have hwo : w ≠ outV g.toZXGraph q := ((hws w).mpr rfl).2
    have hnbr : ∀ z, g.toZXGraph.adj f z = true ↔ (z = outV g.toZXGraph q ∨ z = w) := by
      intro z
      constructor
      · intro hz
        by_cases hzo : z = outIdx g q
        · exact Or.inl hzo
        · exact Or.inr ((hws z).mp ⟨hz, hzo⟩)
      · rintro (rfl | rfl)
        · show g.adj f (outIdx g q) = true
          rw [g.adj_symm]; exact (hout _).mpr rfl
        · exact ((hws _).mpr rfl).1
    obtain ⟨k, hk, hden⟩ := graphDenote_unfuse g.toZXGraph q f w hint hfw hwo hout hnbr
    refine ⟨k, hk, ?_⟩
    rw [peelGates_unitary, toZXGraph_unfuseR, residueAt_eq_phase g hint]
    exact hden

/-- **`wirePhaseAt` is sound.** -/
theorem wirePhaseAt_sound (g g' : ResGraph n n) (q : Fin n) (gs : List (Gate n))
    (h : wirePhaseAt g q = some (gs, g')) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph
      = k • (circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph) := by
  simp only [wirePhaseAt, bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, h⟩ := h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hfs := frontOf_spec g q f hf
    have hint : g.toZXGraph.isInterior f := hfs.1
    have hout : ∀ z, g.toZXGraph.adj (outV g.toZXGraph q) z = true ↔ z = f := hfs.2
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, wireGates_unitary, toZXGraph_zeroPhaseR, residueAt_eq_phase g hint]
    exact graphDenote_frontPhase g.toZXGraph q f hint hout
  · exact absurd h (by simp)

/-- **`uncrossAt` is sound.** -/
theorem uncrossAt_sound (g g' : ResGraph n n) (c t : Fin n) (gs : List (Gate n))
    (h : uncrossAt g c t = some (gs, g')) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph
      = k • (circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph) := by
  by_cases hct : c = t
  · simp [uncrossAt, hct] at h
  · simp only [uncrossAt, ite_eq_right hct, bind, Option.bind_eq_some_iff] at h
    obtain ⟨fc, hfc, ft, hft, h⟩ := h
    split at h
    · exact absurd h (by simp)
    · rename_i hne1
      split at h
      · rename_i wc wt hlc hlt
        split at h
        · exact absurd h (by simp)
        · rename_i hne2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          have hfcs := frontOf_spec g c fc hfc
          have hfts := frontOf_spec g t ft hft
          have hwcs := filter_two_spec g fc (outIdx g c) ft wc hlc
          have hwts := filter_two_spec g ft (outIdx g t) fc wt hlt
          have hintc : g.toZXGraph.isInterior fc := hfcs.1
          have hintt : g.toZXGraph.isInterior ft := hfts.1
          have houtc : ∀ z, g.toZXGraph.adj (outV g.toZXGraph c) z = true ↔ z = fc := hfcs.2
          have houtt : ∀ z, g.toZXGraph.adj (outV g.toZXGraph t) z = true ↔ z = ft := hfts.2
          have hne : fc ≠ ft := fun e => hne1 (Or.inl e)
          have hrc : residueAt g fc = 0 := not_not.mp fun e => hne1 (Or.inr (Or.inl e))
          have hrt : residueAt g ft = 0 := not_not.mp fun e => hne1 (Or.inr (Or.inr (Or.inl e)))
          have hadj : g.adj fc ft = true :=
            Bool.ne_false_iff.mp fun e => hne1 (Or.inr (Or.inr (Or.inr e)))
          have hwc : wc ≠ fc ∧ wc ≠ ft ∧ wc ≠ outV g.toZXGraph c :=
            ⟨fun e => hne2 (Or.inl e), fun e => hne2 (Or.inr (Or.inl e)),
              ((hwcs wc).mpr rfl).2.1⟩
          have hwt : wt ≠ fc ∧ wt ≠ ft ∧ wt ≠ outV g.toZXGraph t :=
            ⟨fun e => hne2 (Or.inr (Or.inr (Or.inl e))),
              fun e => hne2 (Or.inr (Or.inr (Or.inr (Or.inl e)))),
              ((hwts wt).mpr rfl).2.1⟩
          have hnbrc : ∀ z, g.toZXGraph.adj fc z = true ↔
              (z = outV g.toZXGraph c ∨ z = wc ∨ z = ft) := by
            intro z
            constructor
            · intro hz
              by_cases hzo : z = outIdx g c
              · exact Or.inl hzo
              · by_cases hzt : z = ft
                · exact Or.inr (Or.inr hzt)
                · exact Or.inr (Or.inl ((hwcs z).mp ⟨hz, hzo, hzt⟩))
            · rintro (rfl | rfl | rfl)
              · show g.adj fc (outIdx g c) = true
                rw [g.adj_symm]; exact (houtc _).mpr rfl
              · exact ((hwcs _).mpr rfl).1
              · exact hadj
          have hnbrt : ∀ z, g.toZXGraph.adj ft z = true ↔
              (z = outV g.toZXGraph t ∨ z = wt ∨ z = fc) := by
            intro z
            constructor
            · intro hz
              by_cases hzo : z = outIdx g t
              · exact Or.inl hzo
              · by_cases hzc : z = fc
                · exact Or.inr (Or.inr hzc)
                · exact Or.inr (Or.inl ((hwts z).mp ⟨hz, hzo, hzc⟩))
            · rintro (rfl | rfl | rfl)
              · show g.adj ft (outIdx g t) = true
                rw [g.adj_symm]; exact (houtt _).mpr rfl
              · exact ((hwts _).mpr rfl).1
              · exact (g.adj_symm _ _).trans hadj
          obtain ⟨k, hk, hden⟩ := graphDenote_uncross g.toZXGraph c t hct fc ft wc wt hintc hintt
            (toZXGraph_phase_eq_zero g hintc hrc) (toZXGraph_phase_eq_zero g hintt hrt)
            hne hwc hwt houtc houtt hnbrc hnbrt
          refine ⟨k * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, mul_ne_zero hk sqrt_two_inv_ne_zero, ?_⟩
          rw [hden, crossGates_unitary c t hct, toZXGraph_uncrossR, embedGate2_crossGate,
            Matrix.smul_mul, smul_smul]
      · exact absurd h (by simp)

/-- **`frontEdgeAt` is sound.** -/
theorem frontEdgeAt_sound (g g' : ResGraph n n) (c t : Fin n) (gs : List (Gate n))
    (h : frontEdgeAt g c t = some (gs, g')) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph
      = k • (circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph) := by
  by_cases hct : c = t
  · simp [frontEdgeAt, hct] at h
  · simp only [frontEdgeAt, ite_eq_right hct, bind, Option.bind_eq_some_iff] at h
    obtain ⟨fc, hfc, ft, hft, h⟩ := h
    split at h
    · exact absurd h (by simp)
    · rename_i hne1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hfcs := frontOf_spec g c fc hfc
      have hfts := frontOf_spec g t ft hft
      have hne : fc ≠ ft := fun e => hne1 (Or.inl e)
      have hadj : g.adj fc ft = true := Bool.ne_false_iff.mp fun e => hne1 (Or.inr e)
      refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹, sqrt_two_inv_ne_zero, ?_⟩
      rw [edgeGates_unitary c t hct, toZXGraph_removeEdgeR,
        graphDenote_removeEdge_eq g.toZXGraph c t hct fc ft hfcs.1 hfts.1 hne hadj hfcs.2 hfts.2,
        crossGate_eq_hhGate_mul_czGate, Matrix.smul_mul, embedGate2_smul, Matrix.smul_mul]

end CatCrypt.Quantum.ZXGraph
