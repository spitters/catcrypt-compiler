/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernelAbi
import CatCrypt.Crypto.SecureCompilation.VIR.TowerToLimbs
import CatCrypt.Crypto.SecureCompilation.Haxc.EcBytes
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldWideLeak
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldRaise

/-!
# Field programs on arrays that hold several field elements

A straight-line program over field elements is lowered to a program over arrays of words, where
each array holds the limbs of several elements in order: the three Jacobian coordinates of a point
lie in one array of `3 * n` words. The program loads the coordinates of every input array, runs the
limb lowering of the field operations, and stores its results into one output array.

## Main definitions

* `withRets`: the bindings of a straight-line program followed by several results.
* `jacAddProg3`, `jacDblProg3`: the Jacobian addition and doubling with three results.
* `loadG`, `pointCom`: the loads of all input arrays, and the program over arrays.

## Main results

* `jacAddProg3_denote`, `jacDblProg3_denote`: the two programs compute the Jacobian sum and double.
* `pointCom_denote`: when the input arrays hold the encodings of field values, the output array
  holds the encodings of the results of the field program.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.PointArrays

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.BlockLoweringCPS
open CatCrypt.Crypto.SecureCompilation.VIR.MultiBlockLowering
open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialectBlockDescent (pullV)
open CatCrypt.Crypto.SecureCompilation.VIR.TowerToLimbs
open CatCrypt.Crypto.SecureCompilation.VIR.EllipticCurveDialect
open CatCrypt.Crypto.SecureCompilation.VIR.EllipticCurveDialect.JacLower
open CatCrypt.Crypto.SecureCompilation.EcProjectiveGeneric (jacAddGen)
open CatCrypt.Crypto.SecureCompilation.EcProjectiveGenericA (jacDoubleGenA)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont (LimbParams enc)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Curve25519 (w64 MC Pres)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs
open CatCrypt.Crypto.SecureCompilation.Algebraic.EcJacobianLimbs (Jac
  jacAddProg_covered jacDblProg_covered p256Curve)
open CatCrypt.Crypto.SecureCompilation.Algebraic.ModArithLimbTemplate (LeakFixed)
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.EcRoute (wordsAtReg)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldWideLeak
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf wordsFn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (isResRegion)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (abiRegs)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.HashTemplate
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.Hax (LinkedFn)
open _root_.Hax (Value)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)

/-! ## A straight-line program with its bindings kept and several results -/

/-- The context that the bindings of the straight-line program `c` produce: the context
    under all of them. -/
def outCtx {d : Dialect} [DialectSignature d] : {Γ : Ctxt d} → {t : d.Ty} → Com d Γ t → Ctxt d
  | Γ, _, .ret _ => Γ
  | _, _, .var _ b => outCtx b

/-- **A straight-line program with several results**: the bindings of `c` followed by the
    multi-result program `k`, which reads every variable that `c` binds. -/
def withRets {d : Dialect} [DialectSignature d] {ts : List d.Ty} :
    {Γ : Ctxt d} → {t : d.Ty} → (c : Com d Γ t) → MultiReturnCom d (outCtx c) ts →
      MultiReturnCom d Γ ts
  | _, _, .ret _, k => k
  | _, _, .var e b, k => .var e (withRets b k)

/-- Every operation of `withRets c k` satisfies `Good` when those of `c` and of `k` do. -/
theorem withRets_covered {d : Dialect} [DialectSignature d] {ts : List d.Ty}
    {Good : ∀ {Γ : Ctxt d} {t : d.Ty}, Expr d Γ t → Prop} :
    ∀ {Γ : Ctxt d} {t : d.Ty} (c : Com d Γ t) (k : MultiReturnCom d (outCtx c) ts),
      CoveredCom Good c → CoveredM Good k → CoveredM Good (withRets c k)
  | _, _, .ret _, _, _, hk => hk
  | _, _, .var _ b, k, hc, hk => ⟨hc.1, withRets_covered b k hc.2 hk⟩

/-- **The Jacobian addition with its three results**: the `add-2007-bl` bindings of
    `jacAddProg`, returning `X₃`, `Y₃`, `Z₃`. -/
def jacAddProg3 (p : Nat) : MultiReturnCom fieldDialect (inCtxt6 p) (inCtxt3 p) :=
  withRets (jacAddProg p 0) (.ret (.cons (addOutVar p 0) (.cons (addOutVar p 1)
    (.cons (addOutVar p 2) .nil))))

/-- **The Jacobian doubling with its three results** at curve coefficient `a`: the
    `dbl-2007-bl` bindings of `jacDblProg`, returning `X'`, `Y'`, `Z'`. -/
def jacDblProg3 (p : Nat) (a : ZMod p) : MultiReturnCom fieldDialect (inCtxt3 p) (inCtxt3 p) :=
  withRets (jacDblProg p a 0) (.ret (.cons (dblOutVar p 0) (.cons (dblOutVar p 1)
    (.cons (dblOutVar p 2) .nil))))

/-- The value of `jacAddProg3` at the two input triples is the Jacobian sum `jacAddGen`. -/
theorem jacAddProg3_denote {p : Nat} [Fact p.Prime] (J1 J2 : Jac p) :
    (jacAddProg3 p).denote (jacVal2 J1 J2)
      = jacVal1 (jacAddGen J1.1 J1.2.1 J1.2.2 J2.1 J2.2.1 J2.2.2) := by
  rw [← jacAddOps_eq]
  rfl

/-- The value of `jacDblProg3 p a` at the input triple is the Jacobian double
    `jacDoubleGenA a`. -/
theorem jacDblProg3_denote {p : Nat} [Fact p.Prime] (a : ZMod p) (J : Jac p) :
    (jacDblProg3 p a).denote (jacVal1 J) = jacVal1 (jacDoubleGenA a J.1 J.2.1 J.2.2) := by
  rw [← jacDblOps_eq]
  rfl

/-! ## Programs over arrays that hold several field elements -/

section Arrays
variable {n N : Nat}

/-- The field context of the groups `Gs`, one group of field variables per array. -/
@[reducible] def grpFlat : List (Ctxt fieldDialect) → Ctxt fieldDialect
  | [] => []
  | G :: Gs => G ++ grpFlat Gs

/-- The context of one array of `N` words per group. -/
@[reducible] def grpArrs (N : Nat) : List (Ctxt fieldDialect) → Ctxt jasminDialect
  | [] => []
  | _ :: Gs => arrTy N :: grpArrs N Gs

/-- The limbs that the arrays hold, as a valuation of the flattened field context, in the
    order of `grpFlat`. -/
def grpLimbs (n : Nat) : {Gs : List (Ctxt fieldDialect)} → Valuation (grpArrs N Gs) →
    Valuation (ctxFlat (mapTysL n) (grpFlat Gs))
  | [], .nil => .nil
  | G :: Gs, .cons a A =>
      pullV (splitHom (mapTysL n) G (grpFlat Gs)) (hvAppend (arrCoords n a G 0) (grpLimbs n A))

/-- **The loads of every coordinate of every array**: `loadCoords` array by array, followed by
    the continuation on the renaming and on the variables that hold the limbs. -/
def loadG (n : Nat) {bs : List JasminTy} : (Gs : List (Ctxt fieldDialect)) →
    {Δ : Ctxt jasminDialect} → Ctxt.Hom (grpArrs N Gs) Δ →
    (∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' →
      Ctxt.Hom (ctxFlat (mapTysL n) (grpFlat Gs)) Δ' → MC Δ' bs) → MC Δ bs
  | [], _, _, k => k (fun v => v) (fun v => nomatch v)
  | G :: Gs, _, src, k =>
      loadCoords n G 0 (src .here) fun r₁ hx =>
      loadG n Gs (fun v => r₁ (src (.there v))) fun r₂ hr =>
        k (fun v => r₂ (r₁ v)) (fun w => appendHom (fun u => r₂ (hx u)) hr
          (splitHom (mapTysL n) G (grpFlat Gs) w))

/-- **The value of the loads**: when each group fits in an array, the continuation of `loadG`
    runs in a valuation that preserves the outer one and whose limb variables hold `grpLimbs`. -/
theorem loadG_denote (n : Nat) {bs : List JasminTy} (hN : N < 2 ^ 64) :
    ∀ (Gs : List (Ctxt fieldDialect)) {Δ : Ctxt jasminDialect} (src : Ctxt.Hom (grpArrs N Gs) Δ)
      (k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' →
        Ctxt.Hom (ctxFlat (mapTysL n) (grpFlat Gs)) Δ' → MC Δ' bs)
      (W : Valuation Δ) (R : ListDenote bs), (∀ G ∈ Gs, G.length * n ≤ N) →
      (∀ {Δ' : Ctxt jasminDialect} (r : Ctxt.Hom Δ Δ')
          (h : Ctxt.Hom (ctxFlat (mapTysL n) (grpFlat Gs)) Δ') (W' : Valuation Δ'),
          Pres r W W' → pullV h W' = grpLimbs n (pullV src W) → (k r h).denote W' = R) →
      (loadG n Gs src k).denote W = R
  | [], _, _, _, W, _, _, hk => hk (fun v => v) _ W (Pres.id W) rfl
  | G :: Gs, _, src, k, W, R, hfit, hk => by
      refine loadCoords_denote n hN G 0 _ _ W R
        (by have := hfit G (by simp); omega) fun r₁ hx W₁ h₁ hhx => ?_
      refine loadG_denote n hN Gs _ _ W₁ R (fun s hs => hfit s (List.mem_cons_of_mem G hs))
        fun r₂ hr W₂ h₂ hhr => ?_
      refine hk _ _ W₂ (Pres.comp h₁ h₂) ?_
      rw [pullV_comp (fun w => splitHom (mapTysL n) G (grpFlat Gs) w)
        (fun w => appendHom (fun u => r₂ (hx u)) hr w), pullV_appendHom, hhr,
        pullV_comp_pres h₂ hx, hhx, pullV_comp_pres h₁ (fun v => src (.there v))]
      rfl

variable (P : LimbParams n)

/-- The body of the point program: the loads of the input arrays `src`, the lowering of `m`,
    and the stores of its results into the array `o`. -/
def pointBody (N : Nat) (Gs : List (Ctxt fieldDialect)) {Os : Ctxt fieldDialect}
    (m : MultiReturnCom fieldDialect (grpFlat Gs) Os) {Δ : Ctxt jasminDialect}
    (src : Ctxt.Hom (grpArrs N Gs) Δ) (o : Var Δ (arrTy N)) : MC Δ [arrTy N] :=
  loadG n Gs src fun r h =>
    (loweringL P).lowerRM h m fun r₂ vs => storeCoords n Os 0 (r₂ (r o)) (hvToHom vs)

/-- **The program `m` over arrays**: `m` reads the coordinates of the arrays `src` and writes its
    results to the array `o`, which is the value. -/
def pointCom (N : Nat) (Gs : List (Ctxt fieldDialect)) {Os : Ctxt fieldDialect}
    (m : MultiReturnCom fieldDialect (grpFlat Gs) Os) {Δ : Ctxt jasminDialect}
    (src : Ctxt.Hom (grpArrs N Gs) Δ) (o : Var Δ (arrTy N)) : Com jasminDialect Δ (arrTy N) :=
  (pointBody P N Gs m src o).toComHead

/-- **The value of `pointCom`**: when the limbs of the input arrays are the encodings of a
    field valuation `V`, the leading coordinates of the output are the encodings of `m.denote V`. -/
theorem pointCom_denote (hN : N < 2 ^ 64) (Gs : List (Ctxt fieldDialect)) {Os : Ctxt fieldDialect}
    (m : MultiReturnCom fieldDialect (grpFlat Gs) Os) {Δ : Ctxt jasminDialect}
    (src : Ctxt.Hom (grpArrs N Gs) Δ) (o : Var Δ (arrTy N))
    (hin : ∀ G ∈ Gs, G.length * n ≤ N) (hout : Os.length * n ≤ N) (hm : CoveredM (GoodV P) m)
    (V : Valuation (grpFlat Gs)) (W : Valuation Δ)
    (hW : grpLimbs n (pullV src W) = flatVal (fun {t} x => encL P (t := t) x) V) :
    arrCoords n ((pointCom P N Gs m src o).denote W) Os 0
      = flatVal (fun {t} x => encL P (t := t) x) (m.denote V) := by
  have hb : (pointBody P N Gs m src o).denote W = .cons (storeCoordsVal n (o.lookup W) Os 0
      (flatVal (fun {t} x => encL P (t := t) x) (m.denote V))) .nil := by
    refine loadG_denote n hN Gs _ _ _ _ hin fun r h W' hr hh => ?_
    refine (loweringL P).lowerRM_denote_on (fun {t} x => encL P (t := t) x) (GoodV P)
      (blockSquareV P) h m _ W' V _ hm (hh.trans hW) fun r₂ vs W'' h₂ hvs => ?_
    refine (storeCoords_denote n hN _ 0 _ _ W'' (by omega)).trans ?_
    have e : pullV (fun w => hvToHom vs w) W'' = flatVal (fun {t} x => encL P (t := t) x)
        (m.denote V) := (pullV_hvToHom W'' vs).trans hvs
    have e₂ : (r₂ (r o)).lookup W'' = o.lookup W := by rw [h₂, hr]
    rw [e₂]
    exact congrArg (fun x => (HVector.cons (storeCoordsVal n (o.lookup W) Os 0 x) HVector.nil
      : ListDenote [arrTy N])) e
  rw [pointCom, MultiReturnCom.toComHead_denote, hb]
  exact arrCoords_storeCoordsVal n _ _ 0 _ (by omega)

end Arrays

end CatCrypt.Crypto.SecureCompilation.HashTemplate.PointArrays
