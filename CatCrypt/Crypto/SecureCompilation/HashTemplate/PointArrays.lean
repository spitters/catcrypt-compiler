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
* `pointCom_events`: the events of the program do not depend on the contents of the arrays.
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

section Two
variable {n N : Nat} (P : LimbParams n)

/-- **The value of `pointCom` at one array**: when the array holds the encodings of `A`, the
    output holds the encodings of `m.denote A`. -/
theorem pointCom1_denote (hN : N < 2 ^ 64) (G : Ctxt fieldDialect) {Os : Ctxt fieldDialect}
    (m : MultiReturnCom fieldDialect (grpFlat [G]) Os) {Δ : Ctxt jasminDialect}
    (src : Ctxt.Hom (grpArrs N [G]) Δ) (o : Var Δ (arrTy N))
    (hG : G.length * n ≤ N) (hout : Os.length * n ≤ N) (hm : CoveredM (GoodV P) m)
    (A : Valuation G) (W : Valuation Δ)
    (hA : arrCoords n ((src .here).lookup W) G 0
      = flatVal (fun {t} x => encL P (t := t) x) A) :
    arrCoords n ((pointCom P N [G] m src o).denote W) Os 0
      = flatVal (fun {t} x => encL P (t := t) x) (m.denote (hvAppend A .nil)) := by
  refine pointCom_denote P hN [G] m src o (by simp [hG]) hout hm (hvAppend A .nil) W ?_
  have h3 := pullV_splitHom_flatVal (m := mapTysL n) (fun {t} x => encL P (t := t) x) A .nil
  refine Eq.trans ?_ h3
  rw [← hA]
  rfl

/-- **The value of `pointCom` at two arrays**, with one hypothesis per array: when the arrays
    hold the encodings of `A` and `B`, the output holds the encodings of the value of `m`. -/
theorem pointCom2_denote (hN : N < 2 ^ 64) (G H : Ctxt fieldDialect) {Os : Ctxt fieldDialect}
    (m : MultiReturnCom fieldDialect (grpFlat [G, H]) Os) {Δ : Ctxt jasminDialect}
    (src : Ctxt.Hom (grpArrs N [G, H]) Δ) (o : Var Δ (arrTy N))
    (hG : G.length * n ≤ N) (hH : H.length * n ≤ N) (hout : Os.length * n ≤ N)
    (hm : CoveredM (GoodV P) m) (A : Valuation G) (B : Valuation H) (W : Valuation Δ)
    (hA : arrCoords n ((src .here).lookup W) G 0 = flatVal (fun {t} x => encL P (t := t) x) A)
    (hB : arrCoords n ((src (.there .here)).lookup W) H 0
      = flatVal (fun {t} x => encL P (t := t) x) B) :
    arrCoords n ((pointCom P N [G, H] m src o).denote W) Os 0
      = flatVal (fun {t} x => encL P (t := t) x) (m.denote (hvAppend A (hvAppend B .nil))) := by
  refine pointCom_denote P hN [G, H] m src o (by simp [hG, hH]) hout hm
    (hvAppend A (hvAppend B .nil)) W ?_
  have h3 := pullV_splitHom_flatVal (m := mapTysL n) (fun {t} x => encL P (t := t) x)
    A (hvAppend B .nil)
  have h4 := pullV_splitHom_flatVal (m := mapTysL n) (fun {t} x => encL P (t := t) x) B .nil
  refine Eq.trans ?_ h3
  rw [← h4, ← hA, ← hB]
  rfl

end Two

/-! ## The events of the programs over arrays -/

section Events
variable {n N : Nat} (P : LimbParams n) {Pj : JLeakParams}

/-- The operations of the point programs: those of `ArithAt`, and the doubling. -/
def ArithD (p : Nat) {Γ : Ctxt fieldDialect} {t : FieldTy} (e : Expr fieldDialect Γ t) : Prop :=
  ArithAt p e ∨ e.op = .fieldDouble p

/-- The limb block of an operation of `ArithD` contains no memory access. -/
theorem exprBlock_memFreeD {Γ : Ctxt fieldDialect} {t : FieldTy} (e : Expr fieldDialect Γ t)
    (he : ArithD P.p e) : MemFree ((loweringL P).exprBlock e) := by
  rcases he with h | h
  · exact exprBlock_memFree P e h
  · obtain ⟨op, rfl, args⟩ := e
    simp only at h
    subst h
    change MemFree (lowerOpL P (.fieldDouble P.p))
    rw [lowerOpL]
    simp only [ite_true]
    exact addBlk_memFree P _ _

/-- **The lowering of a program with several results preserves a prefix-closed predicate**: when
    the block of every operation is free of memory accesses and `Q` holds of every continuation,
    `Q` holds of the lowered program. -/
theorem lowerRM_q {Q : ∀ {Γ : Ctxt jasminDialect} {ts : List JasminTy}, MC Γ ts → Prop}
    (hQ : PrefixClosed @Q) {d : Dialect} [DialectSignature d]
    (L : MultiBlockLoweringData d jasminDialect)
    {Good : ∀ {Γ : Ctxt d} {t : d.Ty}, Expr d Γ t → Prop}
    (hB : ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t), Good e → MemFree (L.exprBlock e)) :
    ∀ {Γ : Ctxt d} {ts : List d.Ty} {Δ : Ctxt jasminDialect} {bs : List JasminTy}
      (ren : Ctxt.Hom (L.mapCtx Γ) Δ) (c : MultiReturnCom d Γ ts)
      {k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' →
        HVector (fun u => Var Δ' u) (L.mapCtx ts) → MC Δ' bs},
      CoveredM Good c →
      (∀ {Δ' : Ctxt jasminDialect} (r : Ctxt.Hom Δ Δ') vs, Q (k r vs)) → Q (L.lowerRM ren c k)
  | _, _, _, _, _, .ret _, _, _, hk => by rw [MultiBlockLoweringData.lowerRM]; exact hk _ _
  | _, _, _, _, ren, .var e body, _, hc, hk => by
      rw [MultiBlockLoweringData.lowerRM, MultiBlockLoweringData.lowerBind]
      exact spliceMultiK_q hQ _ (rename_memFree _ _ (hB e hc.1)) fun _ _ =>
        lowerRM_q hQ L hB _ body hc.2 fun _ _ => hk _ _

/-- The loads of the coordinates of one array have fixed events when the continuation has. -/
theorem loadCoords_evFix (hV : ∀ op, Pj.opVT op = none) {bs : List JasminTy} :
    ∀ {Δ : Ctxt jasminDialect} (G : Ctxt fieldDialect) (j : Nat) (a : Var Δ (arrTy N))
      {k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' →
        Ctxt.Hom (ctxFlat (mapTysL n) G) Δ' → MC Δ' bs},
      (∀ {Δ' : Ctxt jasminDialect} (r : Ctxt.Hom Δ Δ') h, EvFix (jLeakModel Pj) (k r h)) →
      EvFix (jLeakModel Pj) (loadCoords n G j a k)
  | _, [], _, _, _, hk => by rw [loadCoords]; exact hk _ _
  | _, _ :: G, _, _, _, hk => by
      rw [loadCoords]
      exact loadLimbs_evFix hV _ _ _ fun _ _ => loadCoords_evFix hV G _ _ fun _ _ => hk _ _

/-- The loads of the coordinates of every array have fixed events when the continuation has. -/
theorem loadG_evFix (hV : ∀ op, Pj.opVT op = none) {bs : List JasminTy} :
    ∀ (Gs : List (Ctxt fieldDialect)) {Δ : Ctxt jasminDialect} (src : Ctxt.Hom (grpArrs N Gs) Δ)
      {k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' →
        Ctxt.Hom (ctxFlat (mapTysL n) (grpFlat Gs)) Δ' → MC Δ' bs},
      (∀ {Δ' : Ctxt jasminDialect} (r : Ctxt.Hom Δ Δ') h, EvFix (jLeakModel Pj) (k r h)) →
      EvFix (jLeakModel Pj) (loadG n Gs src k)
  | [], _, _, _, hk => by rw [loadG]; exact hk _ _
  | _ :: Gs, _, _, _, hk => by
      rw [loadG]
      exact loadCoords_evFix hV _ _ _ fun _ _ => loadG_evFix hV Gs _ fun _ _ => hk _ _

/-- The stores of the limbs of one element have fixed events when the continuation has. -/
theorem storeLimbsK_evFix (hV : ∀ op, Pj.opVT op = none) {bs : List JasminTy} :
    ∀ {Δ : Ctxt jasminDialect} (m j : Nat) (o : Var Δ (arrTy N))
      (h : Ctxt.Hom (Mont.Rn m) Δ)
      {k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' → Var Δ' (arrTy N) → MC Δ' bs},
      (∀ {Δ' : Ctxt jasminDialect} (r : Ctxt.Hom Δ Δ') o', EvFix (jLeakModel Pj) (k r o')) →
      EvFix (jLeakModel Pj) (storeLimbsK m j o h k)
  | _, 0, _, _, _, _, hk => by rw [storeLimbsK]; exact hk _ _
  | _, m + 1, j, o, h, k, hk => by
      rw [storeLimbsK]
      intro V₁ V₂
      rw [Curve25519.bindK, Curve25519.bindK]
      simp only [MultiReturnCom.ctLeak, ComLevelCheck.Expr.ctLeak, ComLevelCheck.opLeak]
      rw [kind_quiet_of_memFree hV _ rfl,
        show (jLeakModel Pj).kind (eStore (n := N) o.there Var.here (h Var.here).there).op =
          .addrAt 1 from rfl]
      simp only [List.nil_append]
      congr 1
      exact storeLimbsK_evFix hV m (j + 1) _ _
        (k := fun r₃ o'' => k (fun v => r₃ v.there.there) o'') (fun _ _ => hk _ _) _ _

/-- The stores of several coordinates into one array have fixed events. -/
theorem storeCoords_evFix (hV : ∀ op, Pj.opVT op = none) :
    ∀ {Δ : Ctxt jasminDialect} (Os : Ctxt fieldDialect) (j : Nat) (o : Var Δ (arrTy N))
      (h : Ctxt.Hom (ctxFlat (mapTysL n) Os) Δ),
      EvFix (jLeakModel Pj) (storeCoords n Os j o h)
  | _, [], _, _, _ => by rw [storeCoords]; intro _ _; rfl
  | _, _ :: Os, _, _, _ => by
      rw [storeCoords]
      exact storeLimbsK_evFix hV _ _ _ _ fun _ _ => storeCoords_evFix hV Os _ _ _

/-- **The program over arrays has fixed events**: at leakage parameters without a variable-time
    operation, the events of `pointCom` do not depend on the contents of the arrays, for every
    field program of additions, subtractions, products, squares, doublings and constants. -/
theorem pointCom_events (hV : ∀ op, Pj.opVT op = none) (Gs : List (Ctxt fieldDialect))
    {Os : Ctxt fieldDialect} (m : MultiReturnCom fieldDialect (grpFlat Gs) Os)
    (hm : CoveredM (ArithD P.p) m) {Δ : Ctxt jasminDialect}
    (src : Ctxt.Hom (grpArrs N Gs) Δ) (o : Var Δ (arrTy N)) :
    LeakFixed (jLeakModel Pj) (pointCom P N Gs m src o) := by
  intro V₁ V₂
  rw [pointCom, ctLeak_toComHead, ctLeak_toComHead]
  exact loadG_evFix hV Gs _ (fun _ _ => lowerRM_q (evFix_prefixClosed hV) _
    (exprBlock_memFreeD P) _ m hm fun _ _ => storeCoords_evFix hV _ _ _ _) V₁ V₂

end Events

end CatCrypt.Crypto.SecureCompilation.HashTemplate.PointArrays
