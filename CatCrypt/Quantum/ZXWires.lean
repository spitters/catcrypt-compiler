/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtractDefs

/-!
# The terminal graph denotes the identity

Two denotation facts the frontier extractor ends on.

An isolated interior spider reads its own bit through nothing but its phase, so
summing that bit out multiplies every entry by `1 + exp (I φ)`. Resetting the
phase to `0` therefore changes the denotation by `(1 + exp (I φ)) / 2`, a
nonzero scalar whenever `φ` is not `π` modulo `2π` (`graphEquiv_zeroPhase`).

A graph of the shape `IsWires` carries, on each wire `q`, one interior spider
`f q` at phase `0` joined to that wire's input and output; every other interior
vertex is isolated at phase `0`. On an assignment pinned by the row `i` and the
column `j`, the two Hadamard edges of wire `q` contract to `[bit_q i = bit_q j]`
when the bit of `f q` is summed out, and each interior bit that is free doubles
the count. The denotation is `2 ^ numInterior / 2 ^ n` times the identity
(`graphDenote_wires`). `IsWires` says nothing about edges between two boundary
vertices, and one such edge breaks the identity, so the theorem takes the
absence of boundary-to-boundary edges as a separate hypothesis.

Both proofs sum one interior bit out at a time with `sum_mul_flip_factor`: a
summand that reads the bit at `v` only through a factor `w (c v)`, the rest
being invariant under the flip at `v`, sums to `(w 0 + w 1) / 2` times the sum
of the rest.

## Main results

* `sum_mul_flip_factor` — summing one interior bit out of the assignment sum.
* `graphEquiv_zeroPhase` — resetting an isolated phase costs the scalar
  `(1 + exp (I φ)) / 2`.
* `graphDenote_wires` — an `IsWires` graph without boundary-to-boundary edges
  denotes `2 ^ numInterior / 2 ^ n` times the identity.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {n : ℕ}

-- `zeroPhase` keeps `numInterior`; unfolding it when implicit arguments are
-- checked lets `Fin g.totalVertices` and `Fin (zeroPhase g v).totalVertices` be
-- identified.
attribute [local implicit_reducible] zeroPhase

/-! ## Summing one bit out -/

/-- Summing over all assignments a summand that reads the bit at `v` only
    through the factor `w (c v)`, with the rest `Φ` invariant under flipping
    that bit, gives `(w 0 + w 1) / 2` times the sum of `Φ`. -/
lemma sum_mul_flip_factor {m : ℕ} (g : ZXGraph m n) (v : Fin g.totalVertices)
    (Φ : (Fin g.totalVertices → Fin 2) → ℂ) (hΦ : ∀ c, Φ (flipAt g v c) = Φ c)
    (w : Fin 2 → ℂ) :
    (∑ c : Fin g.totalVertices → Fin 2, Φ c * w (c v))
      = ((w 0 + w 1) / 2) * ∑ c : Fin g.totalVertices → Fin 2, Φ c := by
  have hflip : (∑ c : Fin g.totalVertices → Fin 2, Φ c * w (c v))
      = ∑ c : Fin g.totalVertices → Fin 2, Φ c * w (bitFlip (c v)) := by
    rw [← Equiv.sum_comp (flipAt g v) (fun c => Φ c * w (c v))]
    exact Finset.sum_congr rfl (fun c _ => by rw [hΦ c, flipAt_self])
  have hpair : ∀ x : Fin 2, w x + w (bitFlip x) = w 0 + w 1 := by
    intro x
    fin_cases x
    · simp [bitFlip]
    · simp [bitFlip, add_comm]
  have h2 : (2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2, Φ c * w (c v)
      = (w 0 + w 1) * ∑ c : Fin g.totalVertices → Fin 2, Φ c := by
    calc (2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2, Φ c * w (c v)
        = (∑ c : Fin g.totalVertices → Fin 2, Φ c * w (c v))
          + ∑ c : Fin g.totalVertices → Fin 2, Φ c * w (bitFlip (c v)) := by
          rw [← hflip]; ring
      _ = ∑ c : Fin g.totalVertices → Fin 2, Φ c * (w (c v) + w (bitFlip (c v))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun c _ => by ring)
      _ = (w 0 + w 1) * ∑ c : Fin g.totalVertices → Fin 2, Φ c := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c _ => by rw [hpair]; ring)
  linear_combination (1 / 2 : ℂ) * h2

/-- The weight of an assignment does not read the bit of an isolated interior
    vertex at phase `0`. -/
lemma assignWeight_flipAt_isolated {m : ℕ} (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = 0)
    (hiso : ∀ z, g.adj v z = false) (c : Fin g.totalVertices → Fin 2) :
    assignWeight g (flipAt g v c) = assignWeight g c := by
  rw [assignWeight, assignWeight]
  congr 1
  · refine Finset.prod_congr rfl (fun x _ => ?_)
    by_cases hx : x = v
    · rw [hx, vertexWeight_phase_zero g v hv hph, vertexWeight_phase_zero g v hv hph]
    · exact vertexWeight_congr g _ _ x (flipAt_of_ne g v c hx)
  · refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [edgeFactor, edgeFactor]
    by_cases hp : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
    · rw [ite_eq_left hp, ite_eq_left hp]
      have h1 : p.1 ≠ v := fun h => by
        have h' := hp.2; rw [h, hiso] at h'; exact Bool.false_ne_true h'
      have h2 : p.2 ≠ v := fun h => by
        have h' := hp.2; rw [h, g.adj_symm, hiso] at h'; exact Bool.false_ne_true h'
      rw [flipAt_of_ne g v c h1, flipAt_of_ne g v c h2]
    · rw [ite_eq_right hp, ite_eq_right hp]

/-! ## Resetting an isolated phase -/

/-- The reset vertex weighs `1` at either bit. -/
lemma vertexWeight_zeroPhase_self (g : ZXGraph n n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (c : Fin g.totalVertices → Fin 2) :
    vertexWeight (zeroPhase g v) c v = 1 := by
  have hge : v.val ≥ n + n := hv
  simp only [vertexWeight, dite_eq_left hge, zeroPhase]
  rw [ite_eq_left (show n + n + (v.val - (n + n)) = v.val by omega)]
  simp

/-- Every other vertex keeps its weight. -/
lemma vertexWeight_zeroPhase_of_ne (g : ZXGraph n n) (v x : Fin g.totalVertices)
    (hx : x ≠ v) (c : Fin g.totalVertices → Fin 2) :
    vertexWeight (zeroPhase g v) c x = vertexWeight g c x := by
  by_cases hi : x.val ≥ n + n
  · have hne : n + n + (x.val - (n + n)) ≠ v.val := by
      intro h; exact hx (Fin.ext (by omega))
    simp only [vertexWeight, dite_eq_left hi, zeroPhase, ite_eq_right hne]
  · simp only [vertexWeight, dite_eq_right hi]

/-- The phase of the reset vertex is `0`. -/
lemma zeroPhase_phase_self (g : ZXGraph n n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) :
    (zeroPhase g v).phase (interiorIndex (zeroPhase g v) v hv) = 0 := by
  show (if n + n + (interiorIndex g v hv).val = v.val then (0 : ℝ)
    else g.phase (interiorIndex g v hv)) = 0
  rw [ite_eq_left (interiorIndex_val g hv)]

/-- The weight under `g` is the weight under the reset graph times the factor
    the removed phase contributes at the vertex's bit. -/
lemma assignWeight_zeroPhase (g : ZXGraph n n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (c : Fin g.totalVertices → Fin 2) :
    assignWeight g c = assignWeight (zeroPhase g v) c *
      (if c v = 1 then Complex.exp (Complex.I * g.phase (interiorIndex g v hv)) else 1) := by
  have hvert : (∏ x : Fin g.totalVertices, vertexWeight g c x)
      = (∏ x : Fin g.totalVertices, vertexWeight (zeroPhase g v) c x) *
        (if c v = 1 then Complex.exp (Complex.I * g.phase (interiorIndex g v hv)) else 1) := by
    have e1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin g.totalVertices))
      (fun x : Fin g.totalVertices => vertexWeight g c x) (Finset.mem_univ v)
    have e2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin g.totalVertices))
      (fun x : Fin g.totalVertices => vertexWeight (zeroPhase g v) c x) (Finset.mem_univ v)
    have e3 : (∏ x ∈ (Finset.univ : Finset (Fin g.totalVertices)).erase v, vertexWeight g c x)
        = ∏ x ∈ (Finset.univ : Finset (Fin g.totalVertices)).erase v,
            vertexWeight (zeroPhase g v) c x :=
      Finset.prod_congr rfl
        (fun x hx => (vertexWeight_zeroPhase_of_ne g v x (Finset.mem_erase.1 hx).1 c).symm)
    rw [← e1, ← e2, vertexWeight_interior g c hv, vertexWeight_zeroPhase_self g v hv c,
      one_mul, e3]
    exact mul_comm _ _
  show (∏ x : Fin g.totalVertices, vertexWeight g c x) * (∏ p, edgeFactor g c p)
    = assignWeight (zeroPhase g v) c *
      (if c v = 1 then Complex.exp (Complex.I * g.phase (interiorIndex g v hv)) else 1)
  rw [hvert]
  exact mul_right_comm _ _ _

/-- Zeroing the phase of an isolated interior vertex changes the denotation by
    the nonzero factor `(1 + exp (I φ)) / 2`, `φ` the phase removed. -/
theorem graphEquiv_zeroPhase (g : ZXGraph n n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hiso : ∀ z, g.adj v z = false)
    (hph : Complex.exp (Complex.I * g.phase (interiorIndex g v hv)) ≠ -1) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g = k • graphDenote (zeroPhase g v) := by
  refine ⟨(1 + Complex.exp (Complex.I * g.phase (interiorIndex g v hv))) / 2,
    div_ne_zero (fun h => hph (by linear_combination h)) two_ne_zero, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  show (∑ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c)
    = _ * ∑ c : Fin g.totalVertices → Fin 2,
      (if compatible (zeroPhase g v) i j c then (1 : ℂ) else 0) * assignWeight (zeroPhase g v) c
  have hK : ∀ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j (flipAt g v c) then (1 : ℂ) else 0)
        = (if compatible g i j c then (1 : ℂ) else 0) := by
    intro c
    have hiff : compatible g i j (flipAt g v c) ↔ compatible g i j c :=
      compatible_update g v hv i j c (bitFlip (c v))
    by_cases h : compatible g i j c
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h (hiff.mp hh)), ite_eq_right h]
  have key := sum_mul_flip_factor g v
    (fun c => (if compatible g i j c then (1 : ℂ) else 0) * assignWeight (zeroPhase g v) c)
    (fun c => by
      rw [hK c]
      exact congrArg (fun z => (if compatible g i j c then (1 : ℂ) else 0) * z)
        (assignWeight_flipAt_isolated (zeroPhase g v) v hv (zeroPhase_phase_self g v hv) hiso c))
    (fun x => if x = 1 then Complex.exp (Complex.I * g.phase (interiorIndex g v hv)) else 1)
  rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left rfl] at key
  have hsum : (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c)
      = ∑ c : Fin g.totalVertices → Fin 2,
        ((if compatible g i j c then (1 : ℂ) else 0) * assignWeight (zeroPhase g v) c) *
          (if c v = 1 then Complex.exp (Complex.I * g.phase (interiorIndex g v hv)) else 1) :=
    Finset.sum_congr rfl (fun c _ => by rw [assignWeight_zeroPhase g v hv c, mul_assoc])
  rw [hsum, key]
  rfl

/-! ## The wires graph -/

/-- The oriented edges of a wires graph, indexed by a wire and a side: from the
    input (`0`) or the output (`1`) of wire `q` to its spider `f q`. -/
def wireEdge (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices) (x : Fin n × Fin 2) :
    Fin g.totalVertices × Fin g.totalVertices :=
  (if x.2 = 0 then inV g x.1 else outV g x.1, f x.1)

lemma wireEdge_mem (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices) (h : IsWires g f)
    (x : Fin n × Fin 2) :
    (wireEdge g f x).1.val < (wireEdge g f x).2.val ∧
      g.adj (wireEdge g f x).1 (wireEdge g f x).2 = true := by
  have hint : (f x.1).val ≥ n + n := h.interior x.1
  have hq := x.1.isLt
  simp only [wireEdge]
  refine ⟨?_, ?_⟩
  · split_ifs <;> simp only [inV_val, outV_val] <;> omega
  · rw [g.adj_symm, h.nbrs x.1]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

lemma wireEdge_injective (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (hf : Function.Injective f) : Function.Injective (wireEdge g f) := by
  rintro ⟨q, s⟩ ⟨r, t⟩ hx
  have hqr : q = r := hf (congrArg Prod.snd hx)
  subst hqr
  have h1 := congrArg Prod.fst hx
  simp only [wireEdge] at h1
  refine Prod.ext rfl ?_
  fin_cases s <;> fin_cases t
  · rfl
  · exact absurd (by simpa using h1) (outV_ne_inV g q q).symm
  · exact absurd (by simpa using h1) (outV_ne_inV g q q)
  · rfl

lemma wireEdge_surjective (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (h : IsWires g f)
    (hbd : ∀ u z, ¬ g.isInterior u → ¬ g.isInterior z → g.adj u z = false)
    (p : Fin g.totalVertices × Fin g.totalVertices)
    (hp : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) :
    ∃ x : Fin n × Fin 2, wireEdge g f x = p := by
  by_cases h2 : g.isInterior p.2
  · by_cases hf : ∃ q, p.2 = f q
    · obtain ⟨q, hq⟩ := hf
      have hadj : g.adj (f q) p.1 = true := by rw [← hq, g.adj_symm]; exact hp.2
      rcases (h.nbrs q p.1).mp hadj with h1 | h1
      · exact ⟨(q, 1), Prod.ext (by simp [wireEdge, h1]) hq.symm⟩
      · exact ⟨(q, 0), Prod.ext (by simp [wireEdge, h1]) hq.symm⟩
    · push Not at hf
      have hz := h.rest_isolated p.2 h2 hf p.1
      rw [g.adj_symm, hp.2] at hz
      exact Bool.noConfusion hz
  · have h1 : ¬ g.isInterior p.1 := by
      intro h1
      have ha : p.1.val ≥ n + n := h1
      have hb : ¬ p.2.val ≥ n + n := h2
      omega
    have hz := hbd p.1 p.2 h1 h2
    rw [hp.2] at hz
    exact Bool.noConfusion hz

/-- The edge product of a wires graph, wire by wire: the Hadamard factor from
    the input to the spider and the one from the output to the spider. -/
lemma prod_edgeFactor_wires (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (h : IsWires g f)
    (hbd : ∀ u z, ¬ g.isInterior u → ¬ g.isInterior z → g.adj u z = false)
    (c : Fin g.totalVertices → Fin 2) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g c p)
      = ∏ q : Fin n, (hadamardMatrix (c (inV g q)) (c (f q)) *
          hadamardMatrix (c (outV g q)) (c (f q))) := by
  rw [Builder.prod_edgeFactor_eq_filter]
  have key :
      (∏ x : Fin n × Fin 2, hadamardMatrix (c (wireEdge g f x).1) (c (wireEdge g f x).2)) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
            p.1.val < p.2.val ∧ g.adj p.1 p.2 = true),
          hadamardMatrix (c p.1) (c p.2) :=
    Finset.prod_nbij (wireEdge g f)
      (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, wireEdge_mem g f h x⟩)
      (fun x _ y _ hxy => wireEdge_injective g f h.injective hxy)
      (fun p hp => by
        obtain ⟨x, hx⟩ := wireEdge_surjective g f h hbd p (Finset.mem_filter.1 hp).2
        exact ⟨x, Finset.mem_coe.2 (Finset.mem_univ _), hx⟩)
      (fun _ _ => rfl)
  rw [← key, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun q _ => by rw [Fin.prod_univ_two]; rfl

/-- Every vertex of a wires graph weighs `1`. -/
lemma vertexWeight_wires (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (h : IsWires g f) (c : Fin g.totalVertices → Fin 2) (x : Fin g.totalVertices) :
    vertexWeight g c x = 1 := by
  by_cases hx : g.isInterior x
  · by_cases hfx : ∃ q, x = f q
    · obtain ⟨q, rfl⟩ := hfx
      exact vertexWeight_phase_zero g (f q) hx (h.phase_zero q) c
    · push Not at hfx
      exact vertexWeight_phase_zero g x hx (h.rest_phase x hx hfx) c
  · exact vertexWeight_boundary g c hx

/-- The weight of an assignment of a wires graph is its edge product alone. -/
lemma assignWeight_wires (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (h : IsWires g f)
    (hbd : ∀ u z, ¬ g.isInterior u → ¬ g.isInterior z → g.adj u z = false)
    (c : Fin g.totalVertices → Fin 2) :
    assignWeight g c
      = ∏ q : Fin n, (hadamardMatrix (c (inV g q)) (c (f q)) *
          hadamardMatrix (c (outV g q)) (c (f q))) := by
  rw [assignWeight, prod_edgeFactor_wires g f h hbd c,
    Finset.prod_eq_one (fun x _ => vertexWeight_wires g f h c x), one_mul]

/-- On a pinned assignment the wire ends carry the bits of `i` and `j`. -/
lemma compat_mul_assignWeight_wires (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (h : IsWires g f)
    (hbd : ∀ u z, ¬ g.isInterior u → ¬ g.isInterior z → g.adj u z = false)
    (i j : Fin (2 ^ n)) (c : Fin g.totalVertices → Fin 2) :
    (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c
      = (if compatible g i j c then (1 : ℂ) else 0) *
        ∏ q : Fin n, (hadamardMatrix (bitOf j.val (n - 1 - q.val)) (c (f q)) *
          hadamardMatrix (bitOf i.val (n - 1 - q.val)) (c (f q))) := by
  by_cases hc : compatible g i j c
  · rw [ite_eq_left hc, one_mul, one_mul, assignWeight_wires g f h hbd c]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    have hq := q.isLt
    have hin : c (inV g q) = bitOf j.val (n - 1 - q.val) := hc.1 ⟨n - 1 - q.val, by omega⟩
    have hout : c (outV g q) = bitOf i.val (n - 1 - q.val) := hc.2 ⟨n - 1 - q.val, by omega⟩
    rw [hin, hout]
  · rw [ite_eq_right hc, zero_mul, zero_mul]

/-- Summing the spiders' bits out, one wire at a time: each wire in `s`
    contributes the average of its factor over the two bits. -/
lemma sum_compat_mul_prod (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (hf : Function.Injective f) (hint : ∀ q, g.isInterior (f q))
    (i j : Fin (2 ^ n)) (w : Fin n → Fin 2 → ℂ) (s : Finset (Fin n)) :
    (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * ∏ q ∈ s, w q (c (f q)))
      = (∏ q ∈ s, (w q 0 + w q 1) / 2) *
        ∑ c : Fin g.totalVertices → Fin 2, (if compatible g i j c then (1 : ℂ) else 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hK : ∀ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j (flipAt g (f a) c) then (1 : ℂ) else 0)
          = (if compatible g i j c then (1 : ℂ) else 0) := by
      intro c
      have hiff : compatible g i j (flipAt g (f a) c) ↔ compatible g i j c :=
        compatible_update g (f a) (hint a) i j c (bitFlip (c (f a)))
      by_cases hc : compatible g i j c
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun hh => hc (hiff.mp hh)), ite_eq_right hc]
    have hstep := sum_mul_flip_factor g (f a)
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * ∏ q ∈ s, w q (c (f q)))
      (fun c => by
        rw [hK c]
        refine congrArg (fun z => (if compatible g i j c then (1 : ℂ) else 0) * z)
          (Finset.prod_congr rfl (fun q hq => ?_))
        rw [flipAt_of_ne g (f a) c (fun hqa => ha (by rw [← hf hqa]; exact hq))])
      (w a)
    rw [Finset.prod_insert ha,
      Finset.sum_congr rfl (fun c _ => show
        (if compatible g i j c then (1 : ℂ) else 0) * ∏ q ∈ insert a s, w q (c (f q))
        = ((if compatible g i j c then (1 : ℂ) else 0) * ∏ q ∈ s, w q (c (f q))) * w a (c (f a))
        by rw [Finset.prod_insert ha]; ring),
      hstep, ih]
    ring

/-! ## Counting the pinned assignments -/

/-- The assignment with inputs pinned to the bits of `j`, outputs to the bits
    of `i`, and interior bits `d`. -/
def pinAssign {m : ℕ} (g : ZXGraph m n) (i j : ℕ) (d : Fin g.numInterior → Fin 2) :
    Fin g.totalVertices → Fin 2 := fun v =>
  if v.val < m then bitOf j v.val
  else if h2 : v.val < m + n then bitOf i (v.val - m)
  else d ⟨v.val - (m + n), by
    have hv := v.isLt; simp only [ZXGraph.totalVertices] at hv; omega⟩

lemma pinAssign_mid {m : ℕ} (g : ZXGraph m n) (i j : ℕ) (d : Fin g.numInterior → Fin 2)
    (k : Fin g.numInterior) :
    pinAssign g i j d ⟨m + n + k.val, by
        have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ = d k := by
  have hk := k.isLt
  rw [pinAssign]
  simp only [ite_eq_right (by omega : ¬ m + n + k.val < m), dite_eq_right (by omega : ¬ m + n + k.val < m + n)]
  exact congrArg d (Fin.ext (show m + n + k.val - (m + n) = k.val by omega))

lemma compatible_pinAssign {m : ℕ} (g : ZXGraph m n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m))
    (d : Fin g.numInterior → Fin 2) :
    compatible g i j (pinAssign g i.val j.val d) := by
  constructor
  · intro k
    have hk := k.isLt
    simp only [pinAssign, ite_eq_left hk]
  · intro k
    have hk := k.isLt
    simp only [pinAssign, ite_eq_right (by omega : ¬ m + k.val < m),
      dite_eq_left (by omega : m + k.val < m + n)]
    rw [Nat.add_sub_cancel_left]

lemma pinAssign_of_compatible {m : ℕ} (g : ZXGraph m n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m))
    (c : Fin g.totalVertices → Fin 2) (hc : compatible g i j c) :
    pinAssign g i.val j.val (fun k => c ⟨m + n + k.val, by
        have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩) = c := by
  funext v
  have hv := v.isLt
  simp only [ZXGraph.totalVertices] at hv
  by_cases h1 : v.val < m
  · rw [pinAssign, ite_eq_left h1, ← hc.1 ⟨v.val, h1⟩]
  · by_cases h2 : v.val < m + n
    · rw [pinAssign, ite_eq_right h1, dite_eq_left h2, ← hc.2 ⟨v.val - m, by omega⟩]
      exact congrArg c (Fin.ext (show m + (v.val - m) = v.val by omega))
    · rw [pinAssign, ite_eq_right h1, dite_eq_right h2]
      exact congrArg c (Fin.ext (show m + n + (v.val - (m + n)) = v.val by omega))

/-- The sum over pinned assignments is the sum over the interior bits. -/
lemma sum_compatible_mul {m : ℕ} (g : ZXGraph m n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m))
    (F : (Fin g.totalVertices → Fin 2) → ℂ) :
    (∑ c : Fin g.totalVertices → Fin 2, (if compatible g i j c then (1 : ℂ) else 0) * F c)
      = ∑ d : Fin g.numInterior → Fin 2, F (pinAssign g i.val j.val d) := by
  rw [show (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * F c)
      = ∑ c ∈ Finset.univ.filter (fun c => compatible g i j c), F c from by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp]
  exact (Finset.sum_nbij' (pinAssign g i.val j.val)
    (fun c k => c ⟨m + n + k.val, by
      have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩)
    (fun d _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, compatible_pinAssign g i j d⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun d _ => funext fun k => pinAssign_mid g i.val j.val d k)
    (fun c hc => pinAssign_of_compatible g i j c (Finset.mem_filter.1 hc).2)
    (fun _ _ => rfl)).symm

/-- There are `2 ^ numInterior` assignments pinned by a row and a column. -/
lemma sum_compatible {m : ℕ} (g : ZXGraph m n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    (∑ c : Fin g.totalVertices → Fin 2, (if compatible g i j c then (1 : ℂ) else 0))
      = (2 : ℂ) ^ g.numInterior := by
  have h := sum_compatible_mul g i j (fun _ => (1 : ℂ))
  simp only [mul_one] at h
  rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  simp

/-! ## The identity -/

/-- The wire-by-wire agreement of the bits of `i` and `j` is `[i = j]`. -/
lemma prod_bitOf_eq (n : ℕ) (i j : Fin (2 ^ n)) :
    (∏ q : Fin n, (if bitOf j.val (n - 1 - q.val) = bitOf i.val (n - 1 - q.val)
        then (1 : ℂ) else 0))
      = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]
    have hne : ∃ q : Fin n, ¬ bitOf j.val (n - 1 - q.val) = bitOf i.val (n - 1 - q.val) := by
      by_contra hcon
      push Not at hcon
      refine hij (Fin.ext (eq_of_bitOf_eq i.isLt j.isLt fun k hk => ?_))
      have hq : bitOf j.val (n - 1 - (n - 1 - k)) = bitOf i.val (n - 1 - (n - 1 - k)) :=
        hcon ⟨n - 1 - k, by omega⟩
      rw [show n - 1 - (n - 1 - k) = k by omega] at hq
      exact hq.symm
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

/-- A graph of the shape `IsWires` with no edge between two boundary vertices
    denotes the identity up to the nonzero scalar `2 ^ numInterior / 2 ^ n`. -/
theorem graphDenote_wires (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices)
    (h : IsWires g f)
    (hbd : ∀ u z, ¬ g.isInterior u → ¬ g.isInterior z → g.adj u z = false) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g = k • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  refine ⟨(2 : ℂ) ^ g.numInterior / 2 ^ n,
    div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero), ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  show (∑ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c) = _
  have hw : ∀ q : Fin n,
      (hadamardMatrix (bitOf j.val (n - 1 - q.val)) 0 * hadamardMatrix (bitOf i.val (n - 1 - q.val)) 0
        + hadamardMatrix (bitOf j.val (n - 1 - q.val)) 1
          * hadamardMatrix (bitOf i.val (n - 1 - q.val)) 1)
      = if bitOf j.val (n - 1 - q.val) = bitOf i.val (n - 1 - q.val) then 1 else 0 := by
    intro q
    rw [← Builder.sum_hadamard_mul_hadamard, Fin.sum_univ_two]
  rw [Finset.sum_congr rfl (fun c _ => compat_mul_assignWeight_wires g f h hbd i j c),
    sum_compat_mul_prod g f h.injective h.interior i j
      (fun q x => hadamardMatrix (bitOf j.val (n - 1 - q.val)) x *
        hadamardMatrix (bitOf i.val (n - 1 - q.val)) x) Finset.univ,
    sum_compatible g i j]
  simp only [hw]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_bitOf_eq n i j]
  ring

end CatCrypt.Quantum.ZXGraph
