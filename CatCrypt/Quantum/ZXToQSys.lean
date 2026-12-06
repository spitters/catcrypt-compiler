/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXOptimizeCat
public import CatCrypt.Quantum.CircuitToZXPar
public import CatCryptCore.Quantum.QSysCatTensor
public import CatCryptCore.Quantum.QOTPReactive

/-!
# ZX diagrams as quantum systems

A ZX diagram on `n` wires whose denotation is a nonzero multiple `c • U` of a unitary `U` gives
a morphism of the quantum system category `QSysCat (Fin (2 ^ n))`: the stateless system with one
event and one output whose activation applies the unitary channel `ρ ↦ U ρ Uᴴ` (a CPM map with one
Kraus operator). The scalar `c` has no effect on the channel, so the morphism depends only on the
class of the diagram up to a nonzero scalar (`ZXCat.ProjEq`).

The assignment is a functor on the unitary fragment of `ZXCat`: it sends composition of diagrams
to the cascade of systems and the identity to the identity. It sends the tensor of diagrams to
the framing tensor of the quantum system category: the system of `f ⊗ g` on the register
`Fin (2 ^ (m + n))` is the cascade of the system of `f` framed on the left factor of
`Fin (2 ^ m) × Fin (2 ^ n)` and the system of `g` framed on the right factor, relabelled along the
index equivalence `finPow2Equiv` of `tensorMatrix`. That cascade is obtained from
`QSysCat.tensor` by activating its left port and then its right port.

Diagrams whose denotation is not proportional to a unitary (projectors, the doubled diagrams of
measurement) have no system here.

## Main definitions

* `ZXToQSys.unitaryInstr U`: the unitary channel of `U` as a subinstrument with one outcome.
* `ZXToQSys.instrSys q`, `ZXToQSys.instrHom q`: the one-activation system of a subinstrument
  `q`, and its morphism of the quantum system category.
* `ZXToQSys.unitaryHom U`: the morphism of the unitary channel of `U`.
* `ZXToQSys.IsProjUnitary f`: the denotation of the ZX morphism `f` is a nonzero multiple of a
  unitary.
* `ZXToQSys.zxHom f h`: the morphism of the quantum system category of such a ZX morphism.

## Main results

* `ZXToQSys.zxHom_eq_unitaryHom`: the morphism of `f` is the one of any unitary `U` with
  `toMat f = c • U` (scalars cancel).
* `ZXToQSys.zxHom_eq_of_projEq`: ZX morphisms equal up to a nonzero scalar give the same system.
* `ZXToQSys.zxHom_id`, `ZXToQSys.zxHom_comp`: functoriality for identities and composition.
* `ZXToQSys.zxHom_tensor`: the diagram tensor goes to the framing tensor.
* `ZXToQSys.tensor_activate`: the framing cascade from `QSysCat.tensor`.
* `ZXToQSys.zxHom_circuitToZX`: the ZX translation of a circuit `c` gives the system of
  `circuitUnitary c`, the unitary of the channel `unitaryDenote c`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXToQSys

open _root_.Quantum CategoryTheory MonoidalCategory
open CatCrypt.Quantum.ReactiveUC CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXCat
  CatCrypt.Quantum.ZXCalculus.ZXDiagram
open scoped Kronecker

/-! ## Unitary channels as subinstruments -/

section Instr

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The unitary channel `ρ ↦ U ρ Uᴴ` of an element of the unitary group:
`QOTPReactive.unitaryOp` at `U`. -/
noncomputable def unitaryInstr (U : Matrix.unitaryGroup A ℂ) : SubInstrument A A Unit :=
  QOTPReactive.unitaryOp (U : Matrix A A ℂ) (by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U)

/-- Unfolding lemma of `unitaryInstr`: its branch is the Kraus map of `U`. -/
theorem unitaryInstr_branch (U : Matrix.unitaryGroup A ℂ) (u : Unit) :
    (unitaryInstr U).branch u = MatrixMap.conj (U : Matrix A A ℂ) :=
  rfl

/-- The unitary channel of `U` is the one of `V` when `U = c • V` with `c` of modulus one. -/
theorem unitaryInstr_eq_of_smul {U V : Matrix.unitaryGroup A ℂ} (c : ℂ)
    (hc : c * (starRingEnd ℂ) c = 1) (h : (U : Matrix A A ℂ) = c • (V : Matrix A A ℂ)) :
    unitaryInstr U = unitaryInstr V := by
  refine DSubInstrument.ext (funext fun u => LinearMap.ext fun ρ => ?_)
  rw [unitaryInstr_branch, unitaryInstr_branch, h]
  simp only [MatrixMap.conj_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rw [show star c * c = 1 by rw [mul_comm]; exact hc, one_smul]

/-- The unitary channel of the identity is the identity subinstrument. -/
theorem unitaryInstr_one : unitaryInstr (1 : Matrix.unitaryGroup A ℂ) = SubInstrument.pure () := by
  refine DSubInstrument.ext (funext fun u => LinearMap.ext fun ρ => ?_)
  simp [unitaryInstr_branch]

/-- Two unitary channels in sequence are the channel of the product. -/
theorem unitaryInstr_bind (U V : Matrix.unitaryGroup A ℂ) :
    (unitaryInstr U).bind (fun _ => unitaryInstr V) = unitaryInstr (V * U) := by
  refine DSubInstrument.ext (funext fun u => ?_)
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply_univ]
  simp [unitaryInstr_branch, MatrixMap.conj_mul]

end Instr

/-! ## One-activation systems -/

section Sys

variable {A : Type} [Fintype A]

/-- The stateless system with one event and one output whose activation runs `q`. -/
noncomputable def instrSys (q : SubInstrument A A Unit) : QRSys A Unit Unit Unit where
  init := ()
  step _ _ := q.bind fun _ => SubInstrument.pure ((), ())

/-- The morphism of the quantum system category of `instrSys q`. -/
noncomputable def instrHom (q : SubInstrument A A Unit) : (⟨Unit⟩ : QSysCat A) ⟶ ⟨Unit⟩ :=
  ⟦⟨Unit, instrSys q⟩⟧

/-- The cascade of two one-activation systems runs the two subinstruments in sequence. -/
theorem instrHom_comp (p q : SubInstrument A A Unit) :
    instrHom p ≫ instrHom q = instrHom (p.bind fun _ => q) :=
  Quotient.sound (QRSys.StepMap.stepEq (f := fun _ => ())
    ⟨rfl, fun t e => by
      simp [instrSys, QRSys.seq_step, SubInstrument.bind_assoc]⟩)

/-- The one-activation system of the identity subinstrument is the identity. -/
theorem instrHom_pure : instrHom (SubInstrument.pure () : SubInstrument A A Unit) = 𝟙 _ :=
  Quotient.sound (QRSys.StepMap.stepEq (f := fun _ => ())
    ⟨rfl, fun t e => by simp [instrSys]⟩)

variable {M N : Type} [Fintype M] [Fintype N]

/-- Framing a one-activation system on the right frames its subinstrument. -/
theorem frameR_map_instrHom (q : SubInstrument M M Unit) :
    (QSysCat.frameR M N).map (instrHom q) = instrHom (q.frame N) :=
  congrArg (fun S => (⟦⟨Unit, S⟩⟧ : (⟨Unit⟩ : QSysCat (M × N)) ⟶ ⟨Unit⟩))
    (QRSys.ext_step rfl fun _ _ => by
      simp [QRSys.frameR, instrSys, SubInstrument.frame_bind])

/-- Framing a one-activation system on the left frames its subinstrument. -/
theorem frameL_map_instrHom (q : SubInstrument N N Unit) :
    (QSysCat.frameL M N).map (instrHom q) = instrHom (OpenSystem.frameLeft q M) :=
  congrArg (fun S => (⟦⟨Unit, S⟩⟧ : (⟨Unit⟩ : QSysCat (M × N)) ⟶ ⟨Unit⟩))
    (QRSys.ext_step rfl fun _ _ => by
      simp [QRSys.frameL, instrSys, OpenSystem.frameLeft_bind, OpenSystem.frameLeft_pure])

/-- Relabelling a one-activation system relabels its subinstrument. -/
theorem relabel_map_instrHom (e : M ≃ N) (q : SubInstrument M M Unit) :
    (QSysCat.relabel e).map (instrHom q) = instrHom (ReactiveUC.relabel e q) :=
  congrArg (fun S => (⟦⟨Unit, S⟩⟧ : (⟨Unit⟩ : QSysCat N) ⟶ ⟨Unit⟩))
    (QRSys.ext_step rfl fun _ _ => by
      simp [QRSys.relabel_step, instrSys, ReactiveUC.relabel_bind, ReactiveUC.relabel_pure])

end Sys

section Unitary

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The morphism of the quantum system category whose activation applies the unitary channel
`ρ ↦ U ρ Uᴴ`. -/
noncomputable def unitaryHom (U : Matrix.unitaryGroup A ℂ) : (⟨Unit⟩ : QSysCat A) ⟶ ⟨Unit⟩ :=
  instrHom (unitaryInstr U)

/-- The unitary channel of the identity is the identity morphism. -/
theorem unitaryHom_one : unitaryHom (1 : Matrix.unitaryGroup A ℂ) = 𝟙 _ := by
  rw [unitaryHom, unitaryInstr_one, instrHom_pure]

/-- The cascade of two unitary channels is the channel of the product. -/
theorem unitaryHom_comp (U V : Matrix.unitaryGroup A ℂ) :
    unitaryHom U ≫ unitaryHom V = unitaryHom (V * U) := by
  rw [unitaryHom, unitaryHom, unitaryHom, instrHom_comp, unitaryInstr_bind]

end Unitary

/-! ## Matrices up to a scalar -/

/-- Unitaries related by nonzero scalars, `c • U = c' • V`, give the same unitary channel. -/
theorem unitaryHom_eq_of_smul {n : ℕ} {U V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {c c' : ℂ}
    (hc : c ≠ 0) (h : c • (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = c' • (V : Matrix _ _ ℂ)) :
    unitaryHom U = unitaryHom V := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have hkey : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = (c⁻¹ * c') • (V : Matrix _ _ ℂ) := by
    rw [← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact congrArg instrHom (unitaryInstr_eq_of_smul _
    (Optimization.ZXBridge.mul_conj_eq_one_of_unitary_smul _ U.2 V.2 hkey) hkey)

/-- Products of scalar multiples: `A = c • U` and `B = d • V` give `B * A = (d * c) • (V * U)`. -/
theorem mul_eq_smul {k : Type} [Fintype k] {A B U V : Matrix k k ℂ} {c d : ℂ}
    (hA : A = c • U) (hB : B = d • V) : B * A = (d * c) • (V * U) := by
  subst hA hB
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Tensors of scalar multiples: `A = c • U` and `B = d • V` give
`tensorMatrix A B = (c * d) • tensorMatrix U V`. -/
theorem tensorMatrix_eq_smul {m n : ℕ} {A U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    {B V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {c d : ℂ} (hA : A = c • U) (hB : B = d • V) :
    tensorMatrix A B = (c * d) • tensorMatrix U V := by
  subst hA hB
  rw [tensorMatrix_eq_kronecker_submatrix, tensorMatrix_eq_kronecker_submatrix,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

/-! ## The functor on the unitary fragment of `ZXCat` -/

/-- The denotation of the ZX morphism `f` is a nonzero multiple of a unitary. -/
def IsProjUnitary {a : ZXCat} (f : a ⟶ a) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin (2 ^ a.n)) ℂ, ∃ c : ℂ, c ≠ 0 ∧
    toMat f = c • (U : Matrix (Fin (2 ^ a.n)) (Fin (2 ^ a.n)) ℂ)

/-- The morphism of the quantum system category on the register `Fin (2 ^ n)` of a ZX morphism
whose denotation is a nonzero multiple of a unitary `U`: the unitary channel of `U`. -/
noncomputable def zxHom {a : ZXCat} (f : a ⟶ a) (h : IsProjUnitary f) :
    (⟨Unit⟩ : QSysCat (Fin (2 ^ a.n))) ⟶ ⟨Unit⟩ :=
  unitaryHom h.choose

/-- **Scalars cancel.** The system of `f` is the unitary channel of any unitary `U` with
`toMat f = c • U`. -/
theorem zxHom_eq_unitaryHom {a : ZXCat} (f : a ⟶ a) (h : IsProjUnitary f)
    (U : Matrix.unitaryGroup (Fin (2 ^ a.n)) ℂ) (c : ℂ)
    (hf : toMat f = c • (U : Matrix (Fin (2 ^ a.n)) (Fin (2 ^ a.n)) ℂ)) :
    zxHom f h = unitaryHom U := by
  obtain ⟨c₀, hc₀, h₀⟩ := h.choose_spec
  exact unitaryHom_eq_of_smul hc₀ (h₀.symm.trans hf)

/-- ZX morphisms equal up to a nonzero scalar give the same system. -/
theorem zxHom_eq_of_projEq {a : ZXCat} {f g : a ⟶ a} (hfg : ProjEq f g) (hf : IsProjUnitary f)
    (hg : IsProjUnitary g) : zxHom f hf = zxHom g hg := by
  obtain ⟨s, -, hsfg⟩ := hfg
  obtain ⟨c, -, hgc⟩ := hg.choose_spec
  exact zxHom_eq_unitaryHom f hf hg.choose (s * c)
    (hsfg.trans ((congrArg (s • ·) hgc).trans (smul_smul _ _ _)))

/-- The identity of `ZXCat` denotes the identity unitary. -/
theorem isProjUnitary_id (a : ZXCat) : IsProjUnitary (𝟙 a) :=
  ⟨1, 1, one_ne_zero, (toMat_idDiagram a.n).trans (by simp)⟩

/-- Composites of morphisms proportional to unitaries are proportional to unitaries. -/
theorem IsProjUnitary.comp {a : ZXCat} {f g : a ⟶ a} (hf : IsProjUnitary f)
    (hg : IsProjUnitary g) : IsProjUnitary (f ≫ g) := by
  obtain ⟨U, c, hc, hU⟩ := hf
  obtain ⟨V, d, hd, hV⟩ := hg
  exact ⟨V * U, d * c, mul_ne_zero hd hc, (toMat_qcomp f g).trans (mul_eq_smul hU hV)⟩

/-- **Identity.** The system of the identity diagram is the identity morphism. -/
theorem zxHom_id (a : ZXCat) : zxHom (𝟙 a) (isProjUnitary_id a) = 𝟙 _ :=
  (zxHom_eq_unitaryHom _ _ 1 1 ((toMat_idDiagram a.n).trans (by simp))).trans
    unitaryHom_one

/-- **Composition.** The system of a composite diagram is the cascade of the systems. -/
theorem zxHom_comp {a : ZXCat} {f g : a ⟶ a} (hf : IsProjUnitary f) (hg : IsProjUnitary g) :
    zxHom (f ≫ g) (hf.comp hg) = zxHom f hf ≫ zxHom g hg := by
  obtain ⟨c, -, hU⟩ := hf.choose_spec
  obtain ⟨d, -, hV⟩ := hg.choose_spec
  exact (zxHom_eq_unitaryHom _ _ _ (d * c)
    ((toMat_qcomp f g).trans (mul_eq_smul hU hV))).trans (unitaryHom_comp _ _).symm

/-! ## The tensor -/

/-- Tensors of morphisms proportional to unitaries are proportional to unitaries. -/
theorem IsProjUnitary.tensor {a b : ZXCat} {f : a ⟶ a} {g : b ⟶ b} (hf : IsProjUnitary f)
    (hg : IsProjUnitary g) : IsProjUnitary (f ⊗ₘ g) := by
  obtain ⟨U, c, hc, hU⟩ := hf
  obtain ⟨V, d, hd, hV⟩ := hg
  exact ⟨QCircuit.tensorUnitary U V, c * d, mul_ne_zero hc hd,
    (toMat_qtensor f g).trans (tensorMatrix_eq_smul hU hV)⟩

/-- The framed unitaries on the two factors, in sequence and relabelled to `Fin (2 ^ (m + n))`,
are the unitary channel of the tensor. -/
theorem relabel_frame_unitaryInstr {m n : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ReactiveUC.relabel (finPow2Equiv m n).symm
        (((unitaryInstr U).frame (Fin (2 ^ n))).bind
          fun _ => OpenSystem.frameLeft (unitaryInstr V) (Fin (2 ^ m))) =
      unitaryInstr (QCircuit.tensorUnitary U V) := by
  refine DSubInstrument.ext (funext fun u => ?_)
  rw [ReactiveUC.relabel_branch, SubInstrument.bind, DSubInstrument.branch_bind_apply_univ]
  simp only [Fintype.univ_unit, Finset.sum_singleton, DSubInstrument.branch_frame_apply,
    OpenSystem.frameLeft_branch, unitaryInstr_branch, MatrixMap.amplify_conj,
    MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, reindexMap_conj,
    QCircuit.tensorUnitary_val, tensorMatrix_eq_kronecker_submatrix, Equiv.symm_symm]
  congr 2
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The unitary channels of `U` framed on the left factor and of `V` framed on the right factor,
in sequence and relabelled to `Fin (2 ^ (m + n))`, are the unitary channel of the tensor. -/
theorem unitaryHom_tensor {m n : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    (QSysCat.relabel (finPow2Equiv m n).symm).map
        ((QSysCat.frameR (Fin (2 ^ m)) (Fin (2 ^ n))).map (unitaryHom U) ≫
          (QSysCat.frameL (Fin (2 ^ m)) (Fin (2 ^ n))).map (unitaryHom V)) =
      unitaryHom (QCircuit.tensorUnitary U V) := by
  rw [unitaryHom, unitaryHom, frameR_map_instrHom, frameL_map_instrHom]
  erw [instrHom_comp]
  exact (relabel_map_instrHom _ _).trans (congrArg instrHom (relabel_frame_unitaryInstr U V))

/-- **Tensor.** The system of the diagram tensor `f ⊗ g` is the cascade of the system of `f`
framed on the left factor and the system of `g` framed on the right factor of
`Fin (2 ^ m) × Fin (2 ^ n)`, relabelled to `Fin (2 ^ (m + n))` along `finPow2Equiv`. -/
theorem zxHom_tensor {a b : ZXCat} {f : a ⟶ a} {g : b ⟶ b} (hf : IsProjUnitary f)
    (hg : IsProjUnitary g) :
    (QSysCat.relabel (finPow2Equiv a.n b.n).symm).map
        ((QSysCat.frameR (Fin (2 ^ a.n)) (Fin (2 ^ b.n))).map (zxHom f hf) ≫
          (QSysCat.frameL (Fin (2 ^ a.n)) (Fin (2 ^ b.n))).map (zxHom g hg)) =
      zxHom (f ⊗ₘ g) (hf.tensor hg) := by
  obtain ⟨c, -, hU⟩ := hf.choose_spec
  obtain ⟨d, -, hV⟩ := hg.choose_spec
  exact (unitaryHom_tensor hf.choose hg.choose).trans
    (zxHom_eq_unitaryHom _ _ (QCircuit.tensorUnitary hf.choose hg.choose)
      (c * d) ((toMat_qtensor f g).trans (tensorMatrix_eq_smul hU hV))).symm

section Activate

variable {M N : Type} [Fintype M] [Fintype N]

/-- Activating the left port and then the right port of the tensor `S.parFramed T` of two
one-activation systems is `S` framed on the right followed by `T` framed on the left; the state
map keeps the state of `S` in the first copy of the tensor and the state of `T` in the second. -/
theorem stepMap_activate {τ υ : Type} (S : QRSys M τ Unit Unit) (T : QRSys N υ Unit Unit) :
    QRSys.StepMap
      ((QRSys.ofFun (Sum.inl : Unit → Unit ⊕ Unit)).seq ((S.parFramed T).seq
        ((QRSys.ofFun (fun _ : Unit ⊕ Unit => ())).seq
          ((QRSys.ofFun (Sum.inr : Unit → Unit ⊕ Unit)).seq ((S.parFramed T).seq
            (QRSys.ofFun (fun _ : Unit ⊕ Unit => ())))))))
      ((S.frameR N).seq (T.frameL M)) (fun s => (s.2.1.1, s.2.2.2.2.1.2)) :=
  ⟨rfl, fun s e => by
    simp [QRSys.seq_step, QRSys.parFramed, SubInstrument.bind_assoc]⟩

/-- **Activation of the framing tensor.** For one-activation morphisms `F` and `G`, the cascade
that activates the left port of `QSysCat.tensor F G` and then its right port is `F` framed on the
right followed by `G` framed on the left. -/
theorem tensor_activate (F : (⟨Unit⟩ : QSysCat M) ⟶ ⟨Unit⟩) (G : (⟨Unit⟩ : QSysCat N) ⟶ ⟨Unit⟩) :
    QSysCat.homOfFun (X := ⟨Unit⟩) (Y := ⟨Unit ⊕ Unit⟩) Sum.inl ≫ QSysCat.tensor F G ≫
        QSysCat.homOfFun (X := ⟨Unit ⊕ Unit⟩) (Y := ⟨Unit⟩) (fun _ => ()) ≫
        QSysCat.homOfFun (X := ⟨Unit⟩) (Y := ⟨Unit ⊕ Unit⟩) Sum.inr ≫ QSysCat.tensor F G ≫
        QSysCat.homOfFun (X := ⟨Unit ⊕ Unit⟩) (Y := ⟨Unit⟩) (fun _ => ()) =
      (QSysCat.frameR M N).map F ≫ (QSysCat.frameL M N).map G := by
  induction F using Quotient.inductionOn with
  | h A =>
  induction G using Quotient.inductionOn with
  | h B =>
  exact Quotient.sound (stepMap_activate A.sys B.sys).stepEq

end Activate

/-! ## Circuits -/

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Optimization.RoutingPerm in
/-- The ZX translation of a circuit denotes a nonzero multiple of a unitary. -/
theorem isProjUnitary_circuitToZX {n : ℕ} (c : Circuit n) :
    IsProjUnitary (hom (CircuitToZX.circuitToZX c)) := by
  obtain ⟨d, hd, h⟩ := CircuitToZX.circuitToZX_denote_circuitUnitary c
  exact ⟨circuitUnitary c, d, hd, h⟩

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Optimization.RoutingPerm in
/-- **Circuits.** The system of the ZX translation of a circuit `c` on `n` wires is the unitary
channel of `circuitUnitary c`, the unitary of `unitaryDenote c` (`unitaryDenote_eq_channel`). -/
theorem zxHom_circuitToZX {n : ℕ} (c : Circuit n) :
    zxHom (hom (CircuitToZX.circuitToZX c)) (isProjUnitary_circuitToZX c) =
      unitaryHom (circuitUnitary c) := by
  obtain ⟨d, -, h⟩ := CircuitToZX.circuitToZX_denote_circuitUnitary c
  exact zxHom_eq_unitaryHom _ _ _ d h

end CatCrypt.Quantum.ZXToQSys
