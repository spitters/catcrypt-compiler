/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrispLang

/-!
# The ladder elaboration of the Qrisp-like language

A second elaboration of `QProg n` in which `control` and `withEq` go through the AND ladder
of relative-phase Toffolis (`AndLadder.andLadder`). A register of `w` qubits takes `w - 1`
ancillae from the head of the pool and gives the rest of the pool to its body, where
`elabGates` takes one ancilla for every width. The demand `w - 1` exceeds one from `w = 3`
on; for `w ≤ 1` no ancilla is taken. The gate list of an environment is linear in `w`: at
most eighteen gates per ancilla and nineteen per gate of the body, where the first
elaboration computes the conjunction of the controls by the ancilla-free `mctrlGates`.

## Main definitions

* `ladderGates cs as U` — the block `U` controlled on `cs` through the ladder on `as`;
* `wtLadder`, `WellTypedLadder` — the typing judgement of the ladder elaboration;
* `elabLadder` — the ladder elaboration;
* `SoundLadder` — the soundness invariant;
* `ladderCost` — the gate-count bound, a function of the syntax.

## Main results

* `listMatrix_ladderGates` — on clean ancillae `ladderGates cs as U` is `U` controlled on `cs`;
* `elabLadder_sound` — on a clean pool the ladder elaboration of a well-typed program acts
  as its denotation `den`, and the denotation is unitary;
* `cleanProj_elabLadder` — the pool is returned clean;
* `elabLadder_eq_elabGates` — the two elaborations act alike where both pools are clean;
* `length_elabLadder_le` — the ladder elaboration has at most `ladderCost p` gates.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates CatCrypt.Quantum.AndAncilla CatCrypt.Quantum.AndLadder
open CatCrypt.Quantum.Uncomputation CatCrypt.Quantum.QRegister CatCrypt.Quantum.QPL
open CatCrypt.Quantum.GateUnitarity (embedGate1_mul embedGate1_conjTranspose embedGate1_map_zero)
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons listMatrix_append invGate
  invGates listMatrix_invGates length_invGates)

namespace CatCrypt.Quantum.QrispLang

variable {n : ℕ}

/-! ## The ladder on a list of controls -/

/-- The block `U` controlled on every qubit of `cs` through the AND ladder on the ancillae
    `as`; with no control it is `U`, and with one control it is `U` controlled on it. -/
def ladderGates : List (Fin n) → List (Fin n) → List (Gate n) → List (Gate n)
  | [], _, U => U
  | c :: cs, as, U => ancillaCtrlGates (andLadder c cs as) (ladderTarget c as) U

/-- The gates of the AND ladder avoid every qubit outside its controls and ancillae. -/
theorem avoids_andLadder {q : Fin n} : ∀ (c : Fin n) (cs as : List (Fin n)), c ≠ q → q ∉ cs →
    q ∉ as → ∀ g ∈ andLadder c cs as, Avoids q g
  | _, [], _, _, _, _ => by simp [andLadder]
  | _, _ :: _, [], _, _, _ => by simp [andLadder]
  | c, c₁ :: cs, a :: as, hc, hcs, has => by
    intro g hg
    have e : andLadder c (c₁ :: cs) (a :: as) = rtofGates c c₁ a ++ andLadder a cs as := rfl
    rw [e, List.mem_append] at hg
    rw [List.mem_cons, not_or] at hcs has
    rcases hg with hg | hg
    · exact avoids_rtofGates hc (Ne.symm hcs.1) (Ne.symm has.1) g hg
    · exact avoids_andLadder a cs as (Ne.symm has.1) hcs.2 has.2 g hg

/-- The gates of `ladderGates` avoid every qubit outside the controls and the ancillae that
    the block avoids. -/
theorem avoids_ladderGates {q : Fin n} {cs as : List (Fin n)} {U : List (Gate n)}
    (hcs : q ∉ cs) (has : q ∉ as) (hU : ∀ g ∈ U, Avoids q g) :
    ∀ g ∈ ladderGates cs as U, Avoids q g := by
  cases cs with
  | nil => exact hU
  | cons c cs =>
    rw [List.mem_cons, not_or] at hcs
    have ht : ladderTarget c as ≠ q := by
      intro e
      have hm : ladderTarget c as ∈ c :: as := List.getLast_mem _
      grind
    exact avoids_ancillaCtrlGates ht (avoids_andLadder c cs as (Ne.symm hcs.1) hcs.2 has) hU

/-- **The ladder on a list of controls.** On clean ancillae `as`, one fewer than the
    controls, `ladderGates cs as U` is `U` controlled on every qubit of `cs`. -/
theorem listMatrix_ladderGates {cs as : List (Fin n)} {U : List (Gate n)}
    (hlen : cs.length - 1 = as.length) (hnd : (cs ++ as).Nodup)
    (hU : ∀ g ∈ U, ∀ q ∈ cs ++ as, Avoids q g) :
    listMatrix (ladderGates cs as U) * cleanProj as
      = mctrlMatrix cs (listMatrix U) * cleanProj as := by
  cases cs with
  | nil => rfl
  | cons c cs => exact listMatrix_ladderCtrl (by simpa using hlen) hnd hU

/-- The clean projector of a split pool. -/
theorem cleanProj_append (as bs : List (Fin n)) :
    cleanProj (as ++ bs) = cleanProj as * cleanProj bs := by
  simp [cleanProj, List.prod_append]

/-- Soundness on the two parts of a split pool, in a ring. -/
theorem mul_split_of_eq {R : Type*} [Ring R] {L M N Pa Pr : R} (hL : L * Pa = M * Pa)
    (hc : Commute Pa Pr) (key : M * Pr = N * Pr) : L * (Pa * Pr) = N * (Pa * Pr) := by
  rw [← mul_assoc, hL, mul_assoc, hc.eq, ← mul_assoc, key, mul_assoc]

/-- Conjugation by `X` of an equation on the range of `P`, for `X` commuting with `P`. -/
theorem conj_mul_of_eq {R : Type*} [Ring R] {X G M P : R} (hc : Commute X P)
    (h : G * P = M * P) : X * G * X * P = X * M * X * P := by
  simp only [mul_assoc]
  rw [hc.eq, ← mul_assoc G, h, mul_assoc]

/-- **The ladder on the head of a pool.** The ladder on the first `k` qubits of a clean pool
    controls on `cs` a block that acts as `D` on the rest of the pool. -/
theorem listMatrix_ladderGates_pool {cs anc : List (Fin n)} {k : ℕ} {U : List (Gate n)}
    {D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hnd : anc.Nodup) (hk : k ≤ anc.length)
    (hlen : cs.length - 1 = k) (hcs : cs.Nodup) (hdis : ∀ q ∈ cs, q ∉ anc)
    (hU : ∀ g ∈ U, ∀ q, q ∈ cs ∨ q ∈ anc.take k → Avoids q g)
    (ih : listMatrix U * cleanProj (anc.drop k) = D * cleanProj (anc.drop k)) :
    listMatrix (ladderGates cs (anc.take k) U) * cleanProj anc
      = mctrlMatrix cs D * cleanProj anc := by
  have hnd2 : (cs ++ anc.take k).Nodup :=
    List.nodup_append.mpr ⟨hcs, hnd.sublist (List.take_sublist _ _),
      fun a ha b hb e => hdis a ha (e ▸ List.mem_of_mem_take hb)⟩
  have hL := listMatrix_ladderGates (cs := cs) (as := anc.take k) (U := U)
    (by rw [List.length_take, Nat.min_eq_left hk, hlen]) hnd2
    (fun g hg q hq => hU g hg q (List.mem_append.mp hq))
  have hcomm : Commute (cleanProj (anc.take k)) (cleanProj (anc.drop k)) :=
    (phaseOn_cleanProj _).commute (phaseOn_cleanProj _)
  have key : mctrlMatrix cs (listMatrix U) * cleanProj (anc.drop k)
      = mctrlMatrix cs D * cleanProj (anc.drop k) := by
    simp only [mctrlMatrix_eq, add_mul, mul_assoc, sub_mul, ih]
  have h := mul_split_of_eq hL hcomm key
  rwa [← cleanProj_append, List.take_append_drop] at h

/-! ## Typing -/

/-- The typing judgement of the ladder elaboration against a pool `anc` of clean qubits. It
    is `wt` except at `control` and `withEq`: a register of `w` qubits takes the first
    `w - 1` qubits of the pool as the ancillae of its ladder, these avoid the body, the
    register is disjoint from the body and the pool, and the body is typed against the rest
    of the pool. -/
def wtLadder : QProg n → List (Fin n) → Bool
  | .skip, _ => true
  | .gate g, anc => g.support.all fun q => decide (q ∉ anc)
  | .atom o, anc => (atomSupport o).all fun q => decide (q ∉ anc)
  | .seq p q, anc => wtLadder p anc && wtLadder q anc
  | .control (w := w) r p, anc =>
    decide (w - 1 ≤ anc.length)
      && (regQubits r).all (fun q => decide (q ∉ fp p) && decide (q ∉ anc))
      && (anc.take (w - 1)).all (fun a => decide (a ∉ fp p))
      && wtLadder p (anc.drop (w - 1))
  | .withEq (w := w) r _ p, anc =>
    decide (w - 1 ≤ anc.length)
      && (regQubits r).all (fun q => decide (q ∉ fp p) && decide (q ∉ anc))
      && (anc.take (w - 1)).all (fun a => decide (a ∉ fp p))
      && wtLadder p (anc.drop (w - 1))
  | .invert p, anc => wtLadder p anc
  | .conjugate u v, anc => wtLadder u anc && wtLadder v anc
  | .compute a ins c u, anc =>
    decide (a ∈ anc) && decide (a ∉ regQubits ins)
      && (regQubits ins).all (fun q => decide (q ∉ anc))
      && c.all RevOp.qfree && c.all (RevOp.within (a :: regQubits ins))
      && c.all (fun o => (regQubits ins).all fun q => o.permeable q)
      && (a :: regQubits ins).all (fun q => perm q u)
      && wtLadder u (anc.erase a)

/-- A program is well typed for the ladder elaboration against a pool of distinct clean
    qubits. -/
def WellTypedLadder (anc : List (Fin n)) (p : QProg n) : Prop :=
  anc.Nodup ∧ wtLadder p anc = true

instance (anc : List (Fin n)) (p : QProg n) : Decidable (WellTypedLadder anc p) := by
  unfold WellTypedLadder; infer_instance

/-! ## Elaboration -/

/-- The gate list of the ladder elaboration: `control` and `withEq` on a register of `w`
    qubits use the AND ladder on the first `w - 1` qubits of the pool. -/
def elabLadder : QProg n → List (Fin n) → List (Gate n)
  | .skip, _ => []
  | .gate g, _ => [g]
  | .atom o, _ => o.gates
  | .seq p q, anc => elabLadder p anc ++ elabLadder q anc
  | .control (w := w) r p, anc =>
    ladderGates (regQubits r) (anc.take (w - 1)) (elabLadder p (anc.drop (w - 1)))
  | .withEq (w := w) r v p, anc =>
    r.xPattern v
      ++ ladderGates (regQubits r) (anc.take (w - 1)) (elabLadder p (anc.drop (w - 1)))
      ++ r.xPattern v
  | .invert p, anc => invGates (elabLadder p anc)
  | .conjugate u v, anc =>
    elabLadder u anc ++ elabLadder v anc ++ invGates (elabLadder u anc)
  | .compute a _ c u, anc =>
    revGates c ++ elabLadder u (anc.erase a) ++ revGates (c.reverse.flatMap RevOp.inv)

/-! ## Footprint and permeability under the ladder typing -/

/-- The footprint of a program typed for the ladder elaboration is disjoint from the pool. -/
theorem not_mem_pool_of_mem_fp_ladder :
    ∀ (p : QProg n) (anc : List (Fin n)), wtLadder p anc = true → ∀ q ∈ fp p, q ∉ anc := by
  intro p
  induction p with
  | skip => simp [fp]
  | gate g => simp [fp, wtLadder]
  | atom o => simp [fp, wtLadder]
  | seq p q ihp ihq =>
    intro anc h x hx
    simp only [wtLadder, Bool.and_eq_true] at h
    rcases List.mem_append.mp hx with hx | hx
    exacts [ihp anc h.1 x hx, ihq anc h.2 x hx]
  | @control w r p ih =>
    intro anc h x hx
    simp only [wtLadder, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases List.mem_append.mp hx with hx | hx
    · exact (h.1.1.2 x hx).2
    · rw [← List.take_append_drop (w - 1) anc, List.mem_append]
      rintro (ht | hd)
      exacts [h.1.2 x ht hx, ih _ h.2 x hx hd]
  | @withEq w r v p ih =>
    intro anc h x hx
    simp only [wtLadder, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases List.mem_append.mp hx with hx | hx
    · exact (h.1.1.2 x hx).2
    · rw [← List.take_append_drop (w - 1) anc, List.mem_append]
      rintro (ht | hd)
      exacts [h.1.2 x ht hx, ih _ h.2 x hx hd]
  | invert p ih => exact ih
  | conjugate u v ihu ihv =>
    intro anc h x hx
    simp only [wtLadder, Bool.and_eq_true] at h
    rcases List.mem_append.mp hx with hx | hx
    exacts [ihu anc h.1 x hx, ihv anc h.2 x hx]
  | compute a ins c u ih =>
    intro anc h x hx
    simp only [wtLadder, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hins⟩, -⟩, hw⟩, -⟩, -⟩, hu⟩ := h
    rw [List.all_eq_true] at hins hw
    rcases List.mem_append.mp hx with hx | hx
    · exact of_decide_eq_true (hins x hx)
    · obtain ⟨hx, hxa⟩ := List.mem_filter.mp hx
      have hxa : x ≠ a := of_decide_eq_true hxa
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx
        have := atomSupport_subset_of_within (hw o ho) x hxo
        exact of_decide_eq_true (hins x ((List.mem_cons.mp this).resolve_left hxa))
      · exact fun hmem => ih _ hu x hx ((List.mem_erase_of_ne hxa).mpr hmem)

/-- The ladder elaboration of a program that passes the typing judgement avoids every qubit
    outside the footprint and the pool. -/
theorem avoids_elabLadder {q : Fin n} :
    ∀ (p : QProg n) (anc : List (Fin n)), wtLadder p anc = true → q ∉ fp p → q ∉ anc →
      ∀ g ∈ elabLadder p anc, Avoids q g := by
  intro p
  induction p with
  | skip => simp [elabLadder]
  | gate g =>
    intro anc _ hq _ g' hg'
    rw [elabLadder, List.mem_singleton] at hg'
    exact hg' ▸ avoids_of_not_mem_support hq
  | atom o =>
    intro anc _ hq _
    exact avoids_gates_of_not_mem_atomSupport hq
  | seq p₁ p₂ ih₁ ih₂ =>
    intro anc h hq ha g hg
    simp only [wtLadder, Bool.and_eq_true] at h
    rw [fp, List.mem_append, not_or] at hq
    rcases List.mem_append.mp hg with hg | hg
    exacts [ih₁ anc h.1 hq.1 ha g hg, ih₂ anc h.2 hq.2 ha g hg]
  | @control w r p ih =>
    intro anc h hq ha
    simp only [wtLadder, Bool.and_eq_true] at h
    rw [fp, List.mem_append, not_or] at hq
    exact avoids_ladderGates hq.1 (fun hm => ha (List.mem_of_mem_take hm))
      (ih _ h.2 hq.2 fun hm => ha (List.mem_of_mem_drop hm))
  | @withEq w r v p ih =>
    intro anc h hq ha g hg
    simp only [wtLadder, Bool.and_eq_true] at h
    rw [fp, List.mem_append, not_or] at hq
    have hX : ∀ g ∈ r.xPattern (n := n) v, Avoids q g := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact fun e => hq.1 (List.mem_ofFn.mpr ⟨i, e⟩)
    simp only [elabLadder, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact hX g hg
    · exact avoids_ladderGates hq.1 (fun hm => ha (List.mem_of_mem_take hm))
        (ih _ h.2 hq.2 fun hm => ha (List.mem_of_mem_drop hm)) g hg
    · exact hX g hg
  | invert p ih =>
    intro anc h hq ha g hg
    rw [elabLadder, invGates, List.mem_reverse, List.mem_map] at hg
    obtain ⟨g', hmem, rfl⟩ := hg
    exact avoids_invGate (ih anc h hq ha g' hmem)
  | conjugate u v ihu ihv =>
    intro anc h hq ha g hg
    simp only [wtLadder, Bool.and_eq_true] at h
    rw [fp, List.mem_append, not_or] at hq
    simp only [elabLadder, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact ihu anc h.1 hq.1 ha g hg
    · exact ihv anc h.2 hq.2 ha g hg
    · rw [invGates, List.mem_reverse, List.mem_map] at hg
      obtain ⟨g', hmem, rfl⟩ := hg
      exact avoids_invGate (ihu anc h.1 hq.1 ha g' hmem)
  | compute a ins c u ih =>
    intro anc h hq ha g hg
    simp only [wtLadder, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨haa, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, hu⟩ := h
    rw [List.all_eq_true] at hw
    have hqa : q ≠ a := fun e => ha (e ▸ haa)
    rw [fp, List.mem_append, not_or, List.mem_filter, not_and] at hq
    have hqa' : decide (q ≠ a) = true := decide_eq_true hqa
    have hq2 : q ∉ c.flatMap atomSupport ++ fp u := fun hm => hq.2 hm hqa'
    rw [List.mem_append, not_or] at hq2
    have hat : ∀ o ∈ c, q ∉ atomSupport o := fun o ho hm =>
      hq2.1 (List.mem_flatMap.mpr ⟨o, ho, hm⟩)
    simp only [elabLadder, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.mp hg
      exact avoids_gates_of_not_mem_atomSupport (hat o ho) g hgo
    · exact ih _ hu hq2.2 (fun hm => ha (List.mem_of_mem_erase hm)) g hg
    · obtain ⟨o', ho', hgo⟩ := List.mem_flatMap.mp hg
      obtain ⟨o, ho, hoo⟩ := List.mem_flatMap.mp ho'
      exact avoids_inv_gates_of_not_mem_atomSupport (hat o (List.mem_reverse.mp ho)) g
        (List.mem_flatMap.mpr ⟨o', hoo, hgo⟩)

/-- A program that passes the ladder typing has its registers disjoint from the bodies they
    guard. -/
theorem regDisjoint_of_wtLadder :
    ∀ (p : QProg n) (anc : List (Fin n)), wtLadder p anc = true → regDisjoint p = true := by
  intro p
  induction p with
  | skip | gate _ | atom _ => exact fun _ _ => rfl
  | seq p q ihp ihq | conjugate p q ihp ihq =>
    intro anc h
    simp only [wtLadder, Bool.and_eq_true] at h
    simp only [regDisjoint, Bool.and_eq_true]
    exact ⟨ihp anc h.1, ihq anc h.2⟩
  | control r p ih | withEq r _ p ih =>
    intro anc h
    simp only [wtLadder, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    simp only [regDisjoint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun q hq => (h.1.1.2 q hq).1, ih _ h.2⟩
  | invert p ih => exact ih
  | compute a ins c u ih =>
    intro anc h
    simp only [wtLadder, Bool.and_eq_true] at h
    exact ih _ h.2

/-- Soundness of syntactic permeability under the ladder typing: the denotation keeps the
    bit at every qubit on which the program is permeable. -/
theorem keepsBits_den_of_perm_ladder {q : Fin n} :
    ∀ (p : QProg n) (anc : List (Fin n)), wtLadder p anc = true → perm q p = true →
      KeepsBits [q] (den p) :=
  fun p anc h hq => keepsBits_den_of_regDisjoint (regDisjoint_of_wtLadder p anc h) hq

noncomputable section

/-- The denotation of a program typed for the ladder elaboration commutes with the clean
    projector of its pool. -/
theorem commute_den_cleanProj_ladder {anc : List (Fin n)} {p : QProg n}
    (h : wtLadder p anc = true) : Commute (den p) (cleanProj anc) :=
  commute_cleanProj fun a ha => commOn_den fun hmem =>
    not_mem_pool_of_mem_fp_ladder p anc h a hmem ha

/-! ## Soundness of the ladder elaboration -/

/-- The soundness invariant of the ladder elaboration: on a clean pool the gate list acts as
    the denotation, and the denotation is unitary. -/
def SoundLadder (anc : List (Fin n)) (p : QProg n) : Prop :=
  listMatrix (elabLadder p anc) * cleanProj anc = den p * cleanProj anc
    ∧ den p ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ

/-- The ladder of a typed `control` or `withEq` on the pool: the gate list of the ladder
    around the elaborated body acts as the body's denotation controlled on the register. -/
theorem listMatrix_ladderGates_reg {w : ℕ} {r : Reg n w} {p : QProg n} {anc : List (Fin n)}
    (hnd : anc.Nodup) (hk : w - 1 ≤ anc.length)
    (hr : ∀ q ∈ regQubits r, q ∉ fp p ∧ q ∉ anc) (has : ∀ a ∈ anc.take (w - 1), a ∉ fp p)
    (hp : wtLadder p (anc.drop (w - 1)) = true) (ih : SoundLadder (anc.drop (w - 1)) p) :
    listMatrix (ladderGates (regQubits r) (anc.take (w - 1))
        (elabLadder p (anc.drop (w - 1)))) * cleanProj anc
      = mctrlMatrix (regQubits r) (den p) * cleanProj anc := by
  have hnd' : (anc.take (w - 1) ++ anc.drop (w - 1)).Nodup := by
    rw [List.take_append_drop]; exact hnd
  refine listMatrix_ladderGates_pool hnd hk (by rw [regQubits, List.length_ofFn])
    (List.nodup_ofFn.mpr r.inj) (fun q hq => (hr q hq).2) (fun g hg q hq => ?_) ih.1
  rcases hq with hq | hq
  · exact avoids_elabLadder p _ hp (hr q hq).1
      (fun hm => (hr q hq).2 (List.mem_of_mem_drop hm)) g hg
  · exact avoids_elabLadder p _ hp (has q hq)
      (fun hm => List.disjoint_of_nodup_append hnd' hq hm) g hg

/-- Soundness of sequencing. -/
theorem soundLadder_seq {anc : List (Fin n)} {p q : QProg n} (h : wtLadder p anc = true)
    (hp : SoundLadder anc p) (hq : SoundLadder anc q) : SoundLadder anc (.seq p q) := by
  have hc := commute_den_cleanProj_ladder h
  refine ⟨?_, mul_mem hq.2 hp.2⟩
  change listMatrix (elabLadder p anc ++ elabLadder q anc) * cleanProj anc
    = den q * den p * cleanProj anc
  rw [listMatrix_append, mul_assoc, hp.1, hc.eq, ← mul_assoc, hq.1, mul_assoc, ← hc.eq,
    ← mul_assoc]

/-- Soundness of `control` through the ladder. -/
theorem soundLadder_control {w : ℕ} {r : Reg n w} {p : QProg n} {anc : List (Fin n)}
    (h : WellTypedLadder anc (.control r p)) (ih : SoundLadder (anc.drop (w - 1)) p) :
    SoundLadder anc (.control r p) := by
  have h' := h.2
  simp only [wtLadder, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hk, hr⟩, has⟩, hp⟩ := h'
  have hP := isPred_ctrlProj r
  refine ⟨listMatrix_ladderGates_reg h.1 hk hr has hp ih, ?_⟩
  change mctrlMatrix (regQubits r) (den p) ∈ _
  rw [mctrlMatrix_eq]
  exact one_add_mul_sub_one_mem_unitaryGroup hP.1.2 hP.2
    (commute_of_commOn_forall hP.1.1 fun c hc => commOn_den (hr c hc).1) ih.2

/-- Soundness of `withEq` through the ladder: the `X` pattern of the value conjugates the
    ladder on the register. -/
theorem soundLadder_withEq {w : ℕ} {r : Reg n w} {v : Fin (2 ^ w)} {p : QProg n}
    {anc : List (Fin n)} (h : WellTypedLadder anc (.withEq r v p))
    (ih : SoundLadder (anc.drop (w - 1)) p) : SoundLadder anc (.withEq r v p) := by
  have h' := h.2
  simp only [wtLadder, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hk, hr⟩, has⟩, hp⟩ := h'
  have hP := r.isPred_proj v
  have hcs : ∀ c ∈ regQubits r, CommOn c (den p) := fun c hc => commOn_den (hr c hc).1
  have hxq : ∀ q ∈ r.xQubits v, q ∈ regQubits r := by
    intro q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hXX := r.xPattern_mul_self (n := n) v
  have hXQ : Commute (listMatrix (r.xPattern (n := n) v)) (cleanProj anc) :=
    (commute_of_phaseOn (phaseOn_cleanProj anc) fun g hg q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hg
      rintro rfl
      exact (hr q' (hxq q' hq')).2 hq).symm
  have hXD : Commute (listMatrix (r.xPattern (n := n) v)) (den p) :=
    commute_listMatrix_X fun q hq => hcs q (hxq q hq)
  refine ⟨?_, one_add_mul_sub_one_mem_unitaryGroup hP.2 (conjTranspose_regProj r v)
    (commute_of_commOn_forall hP.1 hcs) ih.2⟩
  change listMatrix (r.xPattern v
      ++ ladderGates (regQubits r) (anc.take (w - 1)) (elabLadder p (anc.drop (w - 1)))
      ++ r.xPattern v) * cleanProj anc = (1 + r.proj v * (den p - 1)) * cleanProj anc
  rw [listMatrix_append, listMatrix_append, ← mul_assoc,
    conj_mul_of_eq hXQ (listMatrix_ladderGates_reg h.1 hk hr has hp ih), mctrlMatrix_eq,
    conj_one_add hXX hXD, regQubits, r.xPattern_conj_prod_proj1]

/-- Soundness of `invert`. -/
theorem soundLadder_invert {anc : List (Fin n)} {p : QProg n} (h : wtLadder p anc = true)
    (ih : SoundLadder anc p) : SoundLadder anc (.invert p) := by
  refine ⟨?_, Unitary.star_mem ih.2⟩
  change listMatrix (invGates (elabLadder p anc)) * cleanProj anc = (den p)ᴴ * cleanProj anc
  rw [listMatrix_invGates]
  exact conjTranspose_mul_of_mul_eq (listMatrix_unitary _) ih.2
    (commute_den_cleanProj_ladder h) ih.1

/-- Soundness of `conjugate`. -/
theorem soundLadder_conjugate {anc : List (Fin n)} {u v : QProg n}
    (hu' : wtLadder u anc = true) (hv' : wtLadder v anc = true)
    (hu : SoundLadder anc u) (hv : SoundLadder anc v) : SoundLadder anc (.conjugate u v) :=
  ⟨listMatrix_conjugate_mul hu.2 (commute_den_cleanProj_ladder hu')
      (commute_den_cleanProj_ladder hv') hu.1 hv.1,
    mul_mem (mul_mem (Unitary.star_mem hu.2) hv.2) hu.2⟩

/-- Soundness of `compute`: the semantic uncomputation theorem and the compression. -/
theorem soundLadder_compute {w : ℕ} {a : Fin n} {ins : Reg n w} {c : List (RevOp n)}
    {u : QProg n} {anc : List (Fin n)} (h : WellTypedLadder anc (.compute a ins c u))
    (ih : SoundLadder (anc.erase a) u) : SoundLadder anc (.compute a ins c u) := by
  have h' := h.2
  simp only [wtLadder, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hains⟩, hins⟩, hq⟩, hw⟩, hp⟩, hperm⟩, hu⟩ := h'
  exact sound_compute_of h.1 ha hains hins hq hw hp (keepsBits_of_forall fun q hq' =>
    keepsBits_den_of_perm_ladder u _ hu (List.all_eq_true.mp hperm q hq')) ih.1 ih.2

/-- **Soundness of the ladder elaboration.** For a program well typed for the ladder
    elaboration, on a clean pool the gate list acts as the denotation, and the denotation is
    unitary. -/
theorem elabLadder_sound :
    ∀ (p : QProg n) (anc : List (Fin n)), WellTypedLadder anc p → SoundLadder anc p := by
  intro p
  induction p with
  | skip =>
    intro anc _
    simp [SoundLadder, elabLadder, den, listMatrix_nil]
  | gate g =>
    intro anc _
    exact ⟨by simp [elabLadder, den, listMatrix_cons, listMatrix_nil],
      (GateUnitarity.gateEmbedding_unitaryGroup g).2⟩
  | atom o =>
    intro anc _
    simp [SoundLadder, elabLadder, den, listMatrix_unitary]
  | seq p q ihp ihq =>
    intro anc h
    have h' := h.2
    simp only [wtLadder, Bool.and_eq_true] at h'
    exact soundLadder_seq h'.1 (ihp anc ⟨h.1, h'.1⟩) (ihq anc ⟨h.1, h'.2⟩)
  | @control w r p ih =>
    intro anc h
    have h' := h.2
    simp only [wtLadder, Bool.and_eq_true] at h'
    exact soundLadder_control h (ih _ ⟨h.1.sublist (List.drop_sublist _ _), h'.2⟩)
  | @withEq w r v p ih =>
    intro anc h
    have h' := h.2
    simp only [wtLadder, Bool.and_eq_true] at h'
    exact soundLadder_withEq h (ih _ ⟨h.1.sublist (List.drop_sublist _ _), h'.2⟩)
  | invert p ih =>
    intro anc h
    exact soundLadder_invert h.2 (ih anc ⟨h.1, h.2⟩)
  | conjugate u v ihu ihv =>
    intro anc h
    have h' := h.2
    simp only [wtLadder, Bool.and_eq_true] at h'
    exact soundLadder_conjugate h'.1 h'.2 (ihu anc ⟨h.1, h'.1⟩) (ihv anc ⟨h.1, h'.2⟩)
  | compute a ins c u ih =>
    intro anc h
    have h' := h.2
    simp only [wtLadder, Bool.and_eq_true] at h'
    exact soundLadder_compute h (ih (anc.erase a) ⟨h.1.erase a, h'.2⟩)

/-- **The pool is returned clean.** The ladder elaboration of a well-typed program maps the
    clean pool into the clean pool. -/
theorem cleanProj_elabLadder {anc : List (Fin n)} {p : QProg n} (h : WellTypedLadder anc p) :
    cleanProj anc * listMatrix (elabLadder p anc) * cleanProj anc
      = listMatrix (elabLadder p anc) * cleanProj anc := by
  rw [mul_assoc, (elabLadder_sound p anc h).1, (commute_den_cleanProj_ladder h.2).eq,
    ← mul_assoc, (isPred_cleanProj anc).1.2]

/-- The two elaborations of a program well typed for both act alike where both pools are
    clean. -/
theorem elabLadder_eq_elabGates {anc anc' : List (Fin n)} {p : QProg n}
    (h : WellTypedLadder anc p) (h' : WellTyped anc' p) :
    listMatrix (elabLadder p anc) * (cleanProj anc * cleanProj anc')
      = listMatrix (elabGates p anc') * (cleanProj anc' * cleanProj anc) := by
  have hc : Commute (cleanProj anc) (cleanProj anc') :=
    (phaseOn_cleanProj _).commute (phaseOn_cleanProj _)
  rw [← mul_assoc, (elabLadder_sound p anc h).1, ← mul_assoc, (elab_sound p anc' h').1,
    mul_assoc, mul_assoc, hc.eq]

end

/-! ## Gate count -/

/-- The AND ladder has at most nine gates per ancilla. -/
theorem length_andLadder_le : ∀ (c : Fin n) (cs as : List (Fin n)),
    (andLadder c cs as).length ≤ 9 * as.length
  | _, [], _ => by simp [andLadder]
  | _, _ :: _, [] => by simp [andLadder]
  | c, c₁ :: cs, a :: as => by
    have e : andLadder c (c₁ :: cs) (a :: as) = rtofGates c c₁ a ++ andLadder a cs as := rfl
    have ih := length_andLadder_le a cs as
    have h9 : (rtofGates c c₁ a).length = 9 := by simp [rtofGates]
    rw [e, List.length_append, h9, List.length_cons]
    omega

/-- `ladderGates` has at most eighteen gates per ancilla and nineteen per gate of the
    block. -/
theorem length_ladderGates_le (cs as : List (Fin n)) (U : List (Gate n)) :
    (ladderGates cs as U).length ≤ 18 * as.length + 19 * U.length := by
  cases cs with
  | nil =>
    change U.length ≤ _
    omega
  | cons c cs =>
    have h1 := length_ancillaCtrlGates (andLadder c cs as) (ladderTarget c as) U
    have h2 := length_andLadder_le c cs as
    change (ancillaCtrlGates (andLadder c cs as) (ladderTarget c as) U).length ≤ _
    omega

/-- The `X` pattern of a value of a register of `w` qubits has at most `w` gates. -/
theorem length_xPattern_le {w : ℕ} (r : Reg n w) (v : Fin (2 ^ w)) :
    (r.xPattern (n := n) v).length ≤ w := by
  rw [Reg.xPattern, List.length_map, Reg.xQubits, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])

/-- The gate-count bound of the ladder elaboration, a function of the syntax: an
    environment on a register of `w` qubits costs eighteen gates for each of its `w - 1`
    ancillae and nineteen for each gate of its body, and `withEq` adds its two `X`
    patterns. -/
def ladderCost : QProg n → ℕ
  | .skip => 0
  | .gate _ => 1
  | .atom o => o.gates.length
  | .seq p q => ladderCost p + ladderCost q
  | .control (w := w) _ p => 18 * (w - 1) + 19 * ladderCost p
  | .withEq (w := w) _ _ p => 2 * w + 18 * (w - 1) + 19 * ladderCost p
  | .invert p => ladderCost p
  | .conjugate u v => 2 * ladderCost u + ladderCost v
  | .compute _ _ c u =>
    (revGates c).length + ladderCost u + (revGates (c.reverse.flatMap RevOp.inv)).length

/-- **Gate count of the ladder elaboration.** For every pool, the gate list of the ladder
    elaboration has at most `ladderCost p` gates: the count is linear in the width of every
    control register. -/
theorem length_elabLadder_le (p : QProg n) :
    ∀ anc : List (Fin n), (elabLadder p anc).length ≤ ladderCost p := by
  induction p with
  | skip => intro anc; simp [elabLadder, ladderCost]
  | gate g => intro anc; simp [elabLadder, ladderCost]
  | atom o => intro anc; simp [elabLadder, ladderCost]
  | seq p q ihp ihq =>
    intro anc
    have h1 := ihp anc
    have h2 := ihq anc
    simp only [elabLadder, ladderCost, List.length_append]
    omega
  | @control w r p ih =>
    intro anc
    have h1 := length_ladderGates_le (regQubits r) (anc.take (w - 1))
      (elabLadder p (anc.drop (w - 1)))
    have h2 := ih (anc.drop (w - 1))
    have h3 : (anc.take (w - 1)).length ≤ w - 1 := List.length_take_le _ _
    simp only [elabLadder, ladderCost]
    omega
  | @withEq w r v p ih =>
    intro anc
    have h1 := length_ladderGates_le (regQubits r) (anc.take (w - 1))
      (elabLadder p (anc.drop (w - 1)))
    have h2 := ih (anc.drop (w - 1))
    have h3 : (anc.take (w - 1)).length ≤ w - 1 := List.length_take_le _ _
    have h4 := length_xPattern_le (n := n) r v
    simp only [elabLadder, ladderCost, List.length_append]
    omega
  | invert p ih =>
    intro anc
    have h1 := ih anc
    simp only [elabLadder, ladderCost, length_invGates]
    omega
  | conjugate u v ihu ihv =>
    intro anc
    have h1 := ihu anc
    have h2 := ihv anc
    simp only [elabLadder, ladderCost, List.length_append, length_invGates]
    omega
  | compute a ins c u ih =>
    intro anc
    have h1 := ih (anc.erase a)
    simp only [elabLadder, ladderCost, List.length_append]
    omega

/-! ## Small instances of the ladder typing

A `control` on a register of three qubits takes two pool qubits; it is rejected on a pool of
one, which the first elaboration accepts. -/

/-- `control` of `X 3` on the register of the qubits `0`, `1`, `2`. -/
def exLadder : QProg 6 := .control (Reg.window (w := 3) (start := 0) (by decide)) (.gate (.X 3))

example : WellTypedLadder [4, 5] exLadder := by decide
example : ¬ WellTypedLadder [4] exLadder := by decide
example : WellTyped [4] exLadder := by decide
example : ¬ WellTypedLadder [3, 4] exLadder := by decide

end CatCrypt.Quantum.QrispLang
