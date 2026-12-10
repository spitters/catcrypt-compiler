/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.DynRefinesWP
public import CatCrypt.Quantum.ControlledGates

/-!
# Replacing a unitary kernel inside a dynamic circuit

A kernel is a gate list `K`, placed in a dynamic circuit as the gate segment
`DCircuit.ofCircuit (Circuit.ofList K)`. A single-hole context `DCtx n m` is a dynamic circuit
with one hole in a sequence, a branch of `ifBit` or the body of `whileBit`; `DCtx.plug` fills it.

Replacing `K` by a kernel `K'` whose matrix is `c • listMatrix K` with `‖c‖ = 1` leaves the
completely positive denotation of every context unchanged (`kernel_replace`). The proof has one
base step and three congruences. The base step is a square of the channel level along identity
arrows (`kernel_sq`): the unitary channel `ρ ↦ U ρ Uᴴ` ignores a scalar of modulus one
(`UnitaryChannel.conjugate_smul_unit`). At a sequence the replacement is horizontal composition
with the unchanged circuit; at `ifBit` and `whileBit` it is the congruence of the denotation,
which depends on the branches and the loop body only through their denotations. In the lax form,
refinement over effect observations, these are `DRefines.seq`, `DRefines.ifBit` and
`DRefines.whileBit` (`kernel_replace_dRefines`).

Under quantum control the scalar is a relative phase. Controlling both kernels on a qubit `q`
(`ControlledGates.ctrlList`) preserves the denotation when the matrices are equal
(`kernel_replace_ctrl`), and fails for a phase: the kernel `Z X Z X` has matrix `-1`, and its
controlled form, which is `Z` on the control, has a channel different from the empty circuit's
(`not_kernel_replace_ctrl_phase`).

## Main definitions

* `DCtx`: single-hole contexts of dynamic circuits
* `DCtx.plug`: filling the hole
* `phaseKernel`: the kernel `Z X Z X` on one qubit, whose matrix is `-1`

## Main results

* `DCtx.denoteCP_plug_congr`, `DCtx.dRefines_plug`: contexts preserve equality of denotations
  and refinement
* `kernel_sq`: the base square of a kernel and a phase-equivalent kernel
* `kernel_replace`: replacing a kernel by a phase-equivalent one in any context preserves the
  denotation
* `kernel_replace_dRefines`, `kernel_replace_sq`: the same as refinement in both directions and
  as a square of the channel level
* `kernel_replace_ctrl`: replacement under quantum control, for kernels with equal matrices
* `not_kernel_replace_ctrl_phase`: under quantum control a global phase of the kernel changes the
  denotation
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open scoped Matrix
open CatCrypt.Refinement CatCrypt.Refinement.WRPLevelsQuantum
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit (pauliX pauliZ)
open CatCrypt.Quantum.Optimization (RoutingPerm.unitaryDenote_eq_channel)
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons)
open CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.Optimization.DynRefinesWP

noncomputable section

namespace CatCrypt.Quantum

/-- Single-hole contexts of dynamic circuits on `n` qubits and `m` classical bits: the hole
sits in a sequence, a branch of a conditional, or the body of a loop. -/
inductive DCtx (n m : ℕ) : Type where
  /-- The hole. -/
  | hole
  /-- A context followed by a circuit. -/
  | seqL (C : DCtx n m) (d : DCircuit n m)
  /-- A circuit followed by a context. -/
  | seqR (d : DCircuit n m) (C : DCtx n m)
  /-- The context in the branch taken when bit `b` is set. -/
  | thn (b : Fin m) (C : DCtx n m) (d : DCircuit n m)
  /-- The context in the branch taken when bit `b` is clear. -/
  | els (b : Fin m) (d : DCircuit n m) (C : DCtx n m)
  /-- The context as the body of the loop on bit `b`. -/
  | body (b : Fin m) (C : DCtx n m)

namespace DCtx

variable {n m : ℕ}

/-- Fill the hole of a context with a circuit. -/
def plug : DCtx n m → DCircuit n m → DCircuit n m
  | .hole, k => k
  | .seqL C d, k => .seq (C.plug k) d
  | .seqR d C, k => .seq d (C.plug k)
  | .thn b C d, k => .ifBit b (C.plug k) d
  | .els b d C, k => .ifBit b d (C.plug k)
  | .body b C, k => .whileBit b (C.plug k)

/-- Circuits with equal denotations have equal denotations in every context. -/
theorem denoteCP_plug_congr (C : DCtx n m) {k k' : DCircuit n m}
    (h : k.denoteCP = k'.denoteCP) : (C.plug k).denoteCP = (C.plug k').denoteCP := by
  induction C with
  | hole => exact h
  | seqL C d ih => funext s; simp only [plug, DCircuit.denoteCP, ih]
  | seqR d C ih => funext s; simp only [plug, DCircuit.denoteCP, ih]
  | thn b C d ih => funext s; simp only [plug, DCircuit.denoteCP, ih]
  | els b d C ih => funext s; simp only [plug, DCircuit.denoteCP, ih]
  | body b C ih => simp only [plug, DCircuit.denoteCP, ih]

end DCtx

namespace Optimization.DynRefinesWP

variable {n m : ℕ}

/-- Refinement over effect observations is reflexive. -/
theorem DRefines.refl (c : DCircuit n m) : DRefines c c := fun _ _ => le_rfl

/-- Circuits with equal denotations refine each other. -/
theorem DRefines.of_denoteCP_eq {c a : DCircuit n m} (h : c.denoteCP = a.denoteCP) :
    DRefines c a := fun Q s => by
  rw [DCircuit.wp_eq_wpQComp_denoteCP, DCircuit.wp_eq_wpQComp_denoteCP, h]

end Optimization.DynRefinesWP

namespace DCtx

variable {n m : ℕ}

/-- Refinement is preserved by every context: `DRefines.seq` with the reflexive refinement of
the other component at a sequence, `DRefines.ifBit` at a branch, `DRefines.whileBit` at a loop
body. -/
theorem dRefines_plug (C : DCtx n m) {k k' : DCircuit n m} (h : DRefines k k') :
    DRefines (C.plug k) (C.plug k') := by
  induction C with
  | hole => exact h
  | seqL C d ih => exact DRefines.seq ih (DRefines.refl d)
  | seqR d C ih => exact DRefines.seq (DRefines.refl d) ih
  | thn b C d ih => exact DRefines.ifBit b ih (DRefines.refl d)
  | els b d C ih => exact DRefines.ifBit b (DRefines.refl d) ih
  | body b C ih => exact DRefines.whileBit b ih

end DCtx

variable {n m : ℕ}

/-- A gate list whose matrix is a scalar of modulus one times another's has the same unitary
channel. -/
theorem unitaryDenote_ofList_eq_of_smul {K K' : List (Gate n)} (c : ℂ) (hc : ‖c‖ = 1)
    (hU : listMatrix K' = c • listMatrix K) :
    unitaryDenote (Circuit.ofList K') = unitaryDenote (Circuit.ofList K) := by
  have hc' : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [RoutingPerm.unitaryDenote_eq_channel, RoutingPerm.unitaryDenote_eq_channel]
  apply UnitaryChannel.unitaryChannel_eq_of_conjugate
  change UnitaryChannel.conjugate (listMatrix K') = UnitaryChannel.conjugate (listMatrix K)
  rw [hU, UnitaryChannel.conjugate_smul_unit _ hc']

/-- Phase-equivalent kernels denote the same gate segment of a dynamic circuit. -/
theorem denoteCP_ofList_eq_of_smul {K K' : List (Gate n)} (c : ℂ) (hc : ‖c‖ = 1)
    (hU : listMatrix K' = c • listMatrix K) :
    (DCircuit.ofCircuit (Circuit.ofList K') : DCircuit n m).denoteCP =
      (DCircuit.ofCircuit (Circuit.ofList K)).denoteCP := by
  have h : cpUnitaryDenote (Circuit.ofList K') = cpUnitaryDenote (Circuit.ofList K) :=
    CPComp.ext (by simp only [cpUnitaryDenote_toQComp, unitaryDenote_ofList_eq_of_smul c hc hU])
  funext s
  rw [DCircuit.denoteCP_ofCircuit, DCircuit.denoteCP_ofCircuit, h]

/-- **Base square.** At the channel level, the gate segment of a kernel on top and that of a
phase-equivalent kernel below, from the same register, along identity arrows. -/
theorem kernel_sq {K K' : List (Gate n)} (c : ℂ) (hc : ‖c‖ = 1)
    (hU : listMatrix K' = c • listMatrix K) (s : CReg m) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (dynH (DCircuit.ofCircuit (Circuit.ofList K)) s)
      (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (dynH (DCircuit.ofCircuit (Circuit.ofList K')) s) :=
  (sq_id_iff _ _).2 (by rw [denoteCP_ofList_eq_of_smul c hc hU])

/-- **Kernel replacement.** Replacing a unitary kernel by one whose matrix differs by a scalar
of modulus one, anywhere in a dynamic circuit (in a sequence, a branch of `ifBit`, the body of
`whileBit`), does not change the completely positive denotation. -/
theorem kernel_replace (K K' : List (Gate n)) (c : ℂ) (hc : ‖c‖ = 1)
    (hU : listMatrix K' = c • listMatrix K) (C : DCtx n m) :
    (C.plug (DCircuit.ofCircuit (Circuit.ofList K'))).denoteCP =
      (C.plug (DCircuit.ofCircuit (Circuit.ofList K))).denoteCP :=
  C.denoteCP_plug_congr (denoteCP_ofList_eq_of_smul c hc hU)

/-- Kernel replacement as refinement in both directions, from the base step by the congruences
`DRefines.seq`, `DRefines.ifBit` and `DRefines.whileBit`. -/
theorem kernel_replace_dRefines (K K' : List (Gate n)) (c : ℂ) (hc : ‖c‖ = 1)
    (hU : listMatrix K' = c • listMatrix K) (C : DCtx n m) :
    DRefines (C.plug (DCircuit.ofCircuit (Circuit.ofList K')))
        (C.plug (DCircuit.ofCircuit (Circuit.ofList K))) ∧
      DRefines (C.plug (DCircuit.ofCircuit (Circuit.ofList K)))
        (C.plug (DCircuit.ofCircuit (Circuit.ofList K'))) :=
  ⟨C.dRefines_plug (DRefines.of_denoteCP_eq (denoteCP_ofList_eq_of_smul c hc hU)),
    C.dRefines_plug (DRefines.of_denoteCP_eq (denoteCP_ofList_eq_of_smul c hc hU).symm)⟩

/-- Kernel replacement as a square of the channel level along identity arrows, from any
register. -/
theorem kernel_replace_sq (K K' : List (Gate n)) (c : ℂ) (hc : ‖c‖ = 1)
    (hU : listMatrix K' = c • listMatrix K) (C : DCtx n m) (s : CReg m) :
    WRPLevels.Sq (channelFamily (2 ^ n))
      (dynH (C.plug (DCircuit.ofCircuit (Circuit.ofList K))) s)
      (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (dynH (C.plug (DCircuit.ofCircuit (Circuit.ofList K'))) s) :=
  (sq_id_iff _ _).2 (by rw [kernel_replace K K' c hc hU C])

/-- **Kernel replacement under quantum control.** Kernels with equal matrices, both controlled
on a qubit `q` they do not act on, can be exchanged in any context. -/
theorem kernel_replace_ctrl (q : Fin n) (K K' : List (Gate n)) (hK : ∀ g ∈ K, Avoids q g)
    (hK' : ∀ g ∈ K', Avoids q g) (hU : listMatrix K' = listMatrix K) (C : DCtx n m) :
    (C.plug (DCircuit.ofCircuit (Circuit.ofList (ctrlList q K')))).denoteCP =
      (C.plug (DCircuit.ofCircuit (Circuit.ofList (ctrlList q K)))).denoteCP :=
  kernel_replace _ _ 1 (by simp)
    (by rw [one_smul, listMatrix_ctrlList hK', listMatrix_ctrlList hK, hU]) C

/-- The kernel `Z X Z X` on qubit `t`; its matrix is `-1`. -/
def phaseKernel (t : Fin n) : List (Gate n) := [.Z t, .X t, .Z t, .X t]

/-- The kernel `Z X Z X` is the empty kernel up to the phase `-1`. -/
theorem listMatrix_phaseKernel (t : Fin n) :
    listMatrix (phaseKernel t) = (-1 : ℂ) • listMatrix ([] : List (Gate n)) := by
  have h2 : pauliX * pauliZ * pauliX * pauliZ = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [phaseKernel, listMatrix_cons, listMatrix_nil, one_mul, gateEmbedding, embedGate1_mul,
    h2, embedGate1_smul, embedGate1_one]

/-- `Z` conjugates `X` to `-X`. -/
theorem pauliZ_mul_pauliX_mul_conjTranspose :
    pauliZ * pauliX * pauliZᴴ = -pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `-1` controlled on `q` is `Z` on `q`. -/
theorem ctrlMatrix_neg_one_smul (q : Fin n) :
    ctrlMatrix q ((-1 : ℂ) • 1) = embedGate1 n q pauliZ := by
  have hz : pauliZ = proj0 + (-1 : ℂ) • proj1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, proj0, proj1]
  rw [ctrlMatrix, hz, embedGate1_map_add, embedGate1_smul, mul_smul_comm, mul_one]

/-- **Phase counterexample under quantum control.** The kernel `Z X Z X` equals the empty
kernel up to the phase `-1` (`listMatrix_phaseKernel`), but controlled on a qubit `q ≠ t` it
denotes a different dynamic circuit than the controlled empty kernel. -/
theorem not_kernel_replace_ctrl_phase {q t : Fin n} (hqt : q ≠ t) :
    (DCircuit.ofCircuit (Circuit.ofList (ctrlList q (phaseKernel t))) : DCircuit n m).denoteCP ≠
      (DCircuit.ofCircuit (Circuit.ofList (ctrlList q ([] : List (Gate n))))).denoteCP := by
  intro h
  have h1 := congrFun h (fun _ => false)
  rw [DCircuit.denoteCP_ofCircuit, DCircuit.denoteCP_ofCircuit] at h1
  have h2 : cpUnitaryDenote (Circuit.ofList (ctrlList q (phaseKernel t))) =
      cpUnitaryDenote (Circuit.ofList (ctrlList q ([] : List (Gate n)))) := by
    have hu : (fun _ : Unit => CPComp.qpure (d := 2 ^ n) ()) = CPComp.qpure :=
      funext fun u => by cases u; rfl
    have := congrArg (fun X => X.qbind fun _ => CPComp.qpure ()) h1
    simpa only [CPComp.qbind_assoc, CPComp.qpure_qbind, hu, CPComp.qbind_qpure] using this
  have h3 := congrArg CPComp.toQComp h2
  rw [cpUnitaryDenote_toQComp, cpUnitaryDenote_toQComp, RoutingPerm.unitaryDenote_eq_channel,
    RoutingPerm.unitaryDenote_eq_channel] at h3
  have h4 := congrArg (fun Q => Q.branch () (embedGate1 n q pauliX)) h3
  change UnitaryChannel.conjugate (listMatrix (ctrlList q (phaseKernel t)))
      (embedGate1 n q pauliX) =
    UnitaryChannel.conjugate (listMatrix (ctrlList q ([] : List (Gate n))))
      (embedGate1 n q pauliX) at h4
  have hav : ∀ g ∈ phaseKernel t, Avoids q g := by
    grind [phaseKernel, Avoids]
  have h0 : ctrlList q ([] : List (Gate n)) = [] := rfl
  rw [listMatrix_ctrlList hav, listMatrix_phaseKernel, h0, listMatrix_nil,
    ctrlMatrix_neg_one_smul] at h4
  simp only [UnitaryChannel.conjugate_apply, embedGate1_conjTranspose, embedGate1_mul,
    pauliZ_mul_pauliX_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one]
    at h4
  have hX : embedGate1 n q pauliX * embedGate1 n q pauliX = 1 := by
    rw [embedGate1_mul, show pauliX * pauliX = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two],
      embedGate1_one]
  have hneg : embedGate1 n q (-pauliX) = -embedGate1 n q pauliX := by
    rw [← neg_one_smul ℂ pauliX, embedGate1_smul, neg_one_smul]
  have hE : embedGate1 n q pauliX = 0 := by
    rw [hneg] at h4
    have h2' : (2 : ℂ) • embedGate1 n q pauliX = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h4]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2').resolve_left two_ne_zero
  have h10 : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 0 := by
    rw [← hX, hE, zero_mul]
  exact one_ne_zero h10

end CatCrypt.Quantum

end
