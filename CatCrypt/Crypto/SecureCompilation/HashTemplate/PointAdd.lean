/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.HashTemplate.PointArrays

/-!
# The Jacobian point addition and doubling on arrays of `3 * n` words

A point in Jacobian coordinates over a prime field is an array of `3 * n` words: the `n` Montgomery
limbs of each coordinate, in order. The file gives the addition and the doubling as programs over
such arrays, for every record `LimbParams n`; P-256 is an instance with `n = 4`.

## Main definitions

* `Holds`: an array holds the Montgomery limbs of a Jacobian triple.
* `pointAdd`: the addition from two arrays into a third.
* `pointAddAcc`: the addition of an array to an accumulator, which it overwrites.
* `pointDbl`: the doubling of one array in place.
* `pointAccKernel`: the linked function of `pointAddAcc`.
* `p256AccCheck`: the check of the kernel at P-256.

## Main results

* `pointAdd_denote`, `pointAddAcc_denote`, `pointDbl_denote`: the values of the programs.
* `pointAddAcc_events`, `pointDbl_events`: the events do not depend on the contents of the arrays.
* `pointAdd_correct_bytes`: the compiled bytes of `pointAdd` compute the group law.
* `pointAccKernel_meets`, `pointAccKernel_linked`, `pointAccKernel_sem`: the linked function
  meets its contract, is a linked kernel, and computes the Jacobian sum on Montgomery limbs.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.PointAdd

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
open CatCrypt.Crypto.SecureCompilation.HashTemplate.PointArrays

/-! ## The point addition: programs and values -/

section PointAdd
variable {n : Nat} (P : LimbParams n)

/-- The renaming that reads the first input from the second variable and the second input from
    the head of the context: the head of a layout context is the last argument. -/
def swapSrc {N : Nat} {G H : Ctxt fieldDialect} {Δ : Ctxt jasminDialect} :
    Ctxt.Hom (grpArrs N [G, H]) (arrTy N :: arrTy N :: Δ)
  | _, .here => .there .here
  | _, .there .here => .here

/-- **The Jacobian addition over three arrays** of `3 * n` words: `q`, `p` and the output,
    from the head of the context. -/
def pointAdd : Com jasminDialect [arrTy (3 * n), arrTy (3 * n), arrTy (3 * n)] (arrTy (3 * n)) :=
  pointCom P (3 * n) [inCtxt3 P.p, inCtxt3 P.p] (jacAddProg3 P.p) swapSrc (.there (.there .here))

/-- **The Jacobian addition over two arrays** of `3 * n` words: `q` and the accumulator, from
    the head of the context. The result is written over the accumulator. -/
def pointAddAcc : Com jasminDialect [arrTy (3 * n), arrTy (3 * n)] (arrTy (3 * n)) :=
  pointCom P (3 * n) [inCtxt3 P.p, inCtxt3 P.p] (jacAddProg3 P.p) swapSrc (.there .here)

/-- Every operation of `jacAddProg3` has a limb template with a value theorem. -/
theorem jacAddProg3_covered : CoveredM (GoodV P) (jacAddProg3 P.p) :=
  withRets_covered _ _ (GoodVB_sound P _ (EcRoute.goodVB_jacAdd P 0)) trivial

/-- The array `a` holds the Montgomery limbs of the three coordinates of `J`, in order. -/
def Holds (a : Fin (3 * n) → BitVec 64) (J : Jac P.p) : Prop :=
  arrCoords n a (inCtxt3 P.p) 0 = flatVal (fun {t} x => encL P (t := t) x) (jacVal1 J)

/-- **The value of `pointAdd`**: the output array holds the Jacobian sum `jacAddGen` of the two
    input triples. -/
theorem pointAdd_denote [Fact P.p.Prime] (hn : 3 * n < 2 ^ 64)
    (q p o : Fin (3 * n) → BitVec 64) (J1 J2 : Jac P.p) (h1 : Holds P p J1) (h2 : Holds P q J2) :
    Holds P ((pointAdd P).denote (.cons q (.cons p (.cons o .nil))))
      (jacAddGen J1.1 J1.2.1 J1.2.2 J2.1 J2.2.1 J2.2.2) := by
  have h := pointCom2_denote P hn (inCtxt3 P.p) (inCtxt3 P.p) (jacAddProg3 P.p) swapSrc
    (.there (.there .here)) (le_of_eq rfl) (le_of_eq rfl) (le_of_eq rfl) (jacAddProg3_covered P)
    (jacVal1 J1) (jacVal1 J2) (.cons q (.cons p (.cons o .nil))) h1 h2
  exact h.trans (congrArg (fun V => flatVal (m := mapTysL n) (fun {t} x => encL P (t := t) x) V)
    (jacAddProg3_denote J1 J2))

/-- **The value of `pointAddAcc`**: the accumulator holds the Jacobian sum `jacAddGen` of the
    two input triples. -/
theorem pointAddAcc_denote [Fact P.p.Prime] (hn : 3 * n < 2 ^ 64)
    (q p : Fin (3 * n) → BitVec 64) (J1 J2 : Jac P.p) (h1 : Holds P p J1) (h2 : Holds P q J2) :
    Holds P ((pointAddAcc P).denote (.cons q (.cons p .nil)))
      (jacAddGen J1.1 J1.2.1 J1.2.2 J2.1 J2.2.1 J2.2.2) := by
  have h := pointCom2_denote P hn (inCtxt3 P.p) (inCtxt3 P.p) (jacAddProg3 P.p) swapSrc
    (.there .here) (le_of_eq rfl) (le_of_eq rfl) (le_of_eq rfl) (jacAddProg3_covered P)
    (jacVal1 J1) (jacVal1 J2) (.cons q (.cons p .nil)) h1 h2
  exact h.trans (congrArg (fun V => flatVal (m := mapTysL n) (fun {t} x => encL P (t := t) x) V)
    (jacAddProg3_denote J1 J2))

/-- Every operation of `jacAddProg3` satisfies `ArithD`. -/
theorem jacAddProg3_coveredD : CoveredM (ArithD P.p) (jacAddProg3 P.p) :=
  withRets_covered _ _ (jacAddProg_covered (fun e => ArithD P.p e)
    (fun _ _ => by simp [eSub, ArithD, ArithAt]) (fun _ _ => by simp [eMul, ArithD, ArithAt])
    (fun _ => by simp [eSq, ArithD, ArithAt]) (fun _ => by simp [eDbl, ArithD, ArithAt]) 0) trivial

/-- **The events of `pointAddAcc` do not depend on the contents of its arrays.** -/
theorem pointAddAcc_events : LeakFixed (jLeakModel JLeakParams.owned) (pointAddAcc P) :=
  pointCom_events P (fun _ => rfl) _ _ (jacAddProg3_coveredD P) _ _

/-! ## The layouts and the bytes theorem -/

/-- The layout of `pointAdd`: the output in `%rdi`, `p` in `%rsi` and `q` in `%rdx`. -/
def pointAddAbi (n : Nat) : AbiLayout :=
  AbiLayout.mk [⟨"out", "%rdi", .words (3 * n)⟩, ⟨"p", "%rsi", .words (3 * n)⟩,
    ⟨"q", "%rdx", .words (3 * n)⟩] [] (.words "%rdi" (3 * n)) [] (-4096) (-8) [] []

/-- The layout of `pointAddAcc`: the accumulator in `%rdi` and `q` in `%rsi`. -/
def pointAccAbi (n : Nat) : AbiLayout :=
  AbiLayout.mk [⟨"acc", "%rdi", .words (3 * n)⟩, ⟨"q", "%rsi", .words (3 * n)⟩] []
    (.words "%rdi" (3 * n)) [] (-4096) (-8) [] []

/-- The valuation of the context of `pointAdd` read off the machine state `sa`. -/
def pointAddVal (n : Nat) (sa : AState) :
    Valuation (d := jasminDialect) [arrTy (3 * n), arrTy (3 * n), arrTy (3 * n)] :=
  .cons (wordsAtReg sa "%rdx" (3 * n)) (.cons (wordsAtReg sa "%rsi" (3 * n))
    (.cons (wordsAtReg sa "%rdi" (3 * n)) .nil))

/-- The valuation of the context of `pointAddAcc` read off the machine state `sa`. -/
def pointAccVal (n : Nat) (sa : AState) :
    Valuation (d := jasminDialect) [arrTy (3 * n), arrTy (3 * n)] :=
  .cons (wordsAtReg sa "%rsi" (3 * n)) (.cons (wordsAtReg sa "%rdi" (3 * n)) .nil)

/-- `pointAddVal` is the valuation of the layout `pointAddAbi`. -/
theorem abiValOf_pointAdd (n : Nat) (sa : AState) :
    AbiValOf (pointAddAbi n) sa (pointAddVal n sa) where
  arg := fun v => by rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl
  reg := fun v => by rcases v with _ | _ | _ | ⟨⟨⟩⟩
  arr := fun v => by rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- `pointAccVal` is the valuation of the layout `pointAccAbi`. -/
theorem abiValOf_pointAcc (n : Nat) (sa : AState) :
    AbiValOf (pointAccAbi n) sa (pointAccVal n sa) where
  arg := fun v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl
  reg := fun v => by rcases v with _ | _ | ⟨⟨⟩⟩
  arr := fun v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **The point addition at the bytes.** For a result `(P', bytes)` of `compileRegion` on
    `pointAdd P` under the layout `pointAddAbi n`: from every machine state `sa` satisfying the
    layout's regions whose input arrays hold the Montgomery limbs of `J1` and `J2`, the bytes
    decode to a program that halts in a state whose output array holds a triple `J`. For affine,
    on-curve, distinct inputs `J` represents `paddF C` of the represented points. -/
theorem pointAdd_correct_bytes [Fact P.p.Prime] (hn : 3 * n < 2 ^ 64) (C : ECParams P.p)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (pointAddAbi n) a (NFProg.ofCom (pointAdd P)) = some (P', bytes))
    (sa : AState) (hreg : (pointAddAbi n).Regions sa) (J1 J2 : Jac P.p)
    (h1 : Holds P (wordsAtReg sa "%rsi" (3 * n)) J1)
    (h2 : Holds P (wordsAtReg sa "%rdx" (3 * n)) J2)
    (hZ1 : J1.2.2 ≠ 0) (hZ2 : J2.2.2 ≠ 0)
    (hC1 : C.onCurve (J1.1 * (J1.2.2 ^ 2)⁻¹) (J1.2.1 * (J1.2.2 ^ 3)⁻¹))
    (hC2 : C.onCurve (J2.1 * (J2.2.2 ^ 2)⁻¹) (J2.2.1 * (J2.2.2 ^ 3)⁻¹))
    (hne : jacToPoint J1 ≠ jacToPoint J2) :
    ∃ prog sa', decodeLprog bytes = some prog
      ∧ Halts aMachine prog 0 sa sa'
      ∧ ∃ (arr : Fin (3 * n) → BitVec 64) (J : Jac P.p),
        (pointAddAbi n).ResultOf sa sa' (Haxc.arrVal arr)
        ∧ Holds P arr J ∧ jacToPoint J = paddF C (jacToPoint J1) (jacToPoint J2) := by
  obtain ⟨prog, sa', hd, hh, hr, -⟩ := compileRegion_correct_wide h sa (pointAddVal n sa)
    (abiValOf_pointAdd n sa) hreg 0 (NFProg.denote_ofCom _ 0 _) rfl
  exact ⟨prog, sa', hd, hh, _, _, hr, pointAdd_denote P hn _ _ _ J1 J2 h1 h2,
    padd_lowers_to_jacobian C J1 J2 hZ1 hZ2 hC1 hC2 hne⟩

/-- The layout `pointAddAbi` has two read-only arrays, so the field `regions_ro` of
    `KernelLayoutData` fails at it. -/
theorem pointAddAbi_two_ro :
    ¬ ((pointAddAbi 4).regions.filter fun p => !isResRegion (pointAddAbi 4) p).length ≤ 1 := by
  decide

end PointAdd

/-! ## The point doubling on one array -/

section PointDbl
variable {n : Nat} (P : LimbParams n)

/-- **The Jacobian doubling on one array** of `3 * n` words at the curve coefficient `a`: the
    result is written over the input. -/
def pointDbl (a : ZMod P.p) : Com jasminDialect [arrTy (3 * n)] (arrTy (3 * n)) :=
  pointCom P (3 * n) [inCtxt3 P.p] (jacDblProg3 P.p a) (fun v => v) .here

/-- Every operation of `jacDblProg3` has a limb template with a value theorem. -/
theorem jacDblProg3_covered (a : ZMod P.p) : CoveredM (GoodV P) (jacDblProg3 P.p a) :=
  withRets_covered _ _ (GoodVB_sound P _ (EcRoute.goodVB_jacDbl P a 0)) trivial

/-- **The value of `pointDbl`**: the array holds the Jacobian double `jacDoubleGenA a` of the
    input triple. -/
theorem pointDbl_denote [Fact P.p.Prime] (hn : 3 * n < 2 ^ 64) (a : ZMod P.p)
    (q : Fin (3 * n) → BitVec 64) (J : Jac P.p) (h1 : Holds P q J) :
    Holds P ((pointDbl P a).denote (.cons q .nil)) (jacDoubleGenA a J.1 J.2.1 J.2.2) := by
  have h := pointCom1_denote P hn (inCtxt3 P.p) (jacDblProg3 P.p a) (fun v => v) .here
    (le_of_eq rfl) (le_of_eq rfl) (jacDblProg3_covered P a) (jacVal1 J) (.cons q .nil) h1
  exact h.trans (congrArg (fun V => flatVal (m := mapTysL n) (fun {t} x => encL P (t := t) x) V)
    (jacDblProg3_denote a J))

/-- Every operation of `jacDblProg3` satisfies `ArithD`. -/
theorem jacDblProg3_coveredD (a : ZMod P.p) : CoveredM (ArithD P.p) (jacDblProg3 P.p a) :=
  withRets_covered _ _ (jacDblProg_covered (fun e => ArithD P.p e)
    (fun _ _ => by simp [eAdd, ArithD, ArithAt]) (fun _ _ => by simp [eSub, ArithD, ArithAt])
    (fun _ _ => by simp [eMul, ArithD, ArithAt]) (fun _ => by simp [eSq, ArithD, ArithAt])
    (fun _ => by simp [eDbl, ArithD, ArithAt]) (fun _ => by simp [eConst, ArithD, ArithAt]) a 0)
    trivial

/-- **The events of `pointDbl` do not depend on the contents of its array.** -/
theorem pointDbl_events (a : ZMod P.p) :
    LeakFixed (jLeakModel JLeakParams.owned) (pointDbl P a) :=
  pointCom_events P (fun _ => rfl) _ _ (jacDblProg3_coveredD P a) _ _

end PointDbl

/-! ## The linked kernel of the addition over two arrays -/

section Kernel
variable {n : Nat} (P : LimbParams n)

/-- The reference function of the kernel: `pointAddAcc` at the decoded accumulator and `q`. -/
def pointAccRef (vals : List Value) : Option (Fin (3 * n) → BitVec 64) :=
  match vals with
  | [av, qv] =>
      (dec (.arr (3 * n) (.word 64)) av).bind fun A =>
      (dec (.arr (3 * n) (.word 64)) qv).map fun Q =>
        (pointAddAcc P).denote (.cons Q (.cons A .nil))
  | _ => none

/-- The reference function at the arguments read off `sa` is the value of `pointAddAcc`. -/
theorem pointAcc_ref_read (sa : AState) :
    pointAccRef P ((pointAccAbi n).args.map (·.read sa))
      = some ((pointAddAcc P).denote (pointAccVal n sa)) := by
  have hvals : (pointAccAbi n).args.map (·.read sa) =
      [.array (wordsAt sa.mem (sa.regs "%rdi") (3 * n)),
        .array (wordsAt sa.mem (sa.regs "%rsi") (3 * n))] := rfl
  rw [hvals]
  simp only [pointAccRef, X86Backend.LinkedFnCallee.dec_arr_wordsAt, Option.bind_some,
    Option.map_some]
  rfl

/-- The reference function is defined only at arguments of the kinds of the layout. -/
theorem pointAcc_ref_kinds : ∀ vals r, pointAccRef P vals = some r →
    vals.map valKind = (pointAccAbi n).args.map (·.kind) := by
  intro vals r h
  unfold pointAccRef at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
    simp only [List.map_cons, List.map_nil, valKind_of_dec_arr hx, valKind_of_dec_arr hy]
    rfl
  · cases h

/-- The general-purpose registers that the kernel may change. -/
def gpClob : List String :=
  ["%rax", "%rbx", "%rcx", "%rdx", "%rsi", "%rdi", "%rbp", "%r8", "%r9", "%r10", "%r11",
    "%r12", "%r13", "%r14", "%r15"]

/-- The store policy of the kernel: the red zone and the accumulator. -/
def pointAccPol (n : Nat) : StorePol := ⟨redZone, [("%rdi", 0, 8 * (3 * n))]⟩

/-- The kernel record of `pointAddAcc` with a frame of `F` bytes. -/
def pointAccData (name : String) (hn : 8 * (3 * n) ≤ 2 ^ 64) (F : Nat)
    (hF : F + redZone + 8 ≤ 2 ^ 64) : TemplateKernelData where
  name := name
  params := [("acc", .arr (3 * n) (.word 64)), ("q", .arr (3 * n) (.word 64))]
  Γ := [arrTy (3 * n), arrTy (3 * n)]
  nOut := 3 * n
  body := pointAddAcc P
  layout := redLayout (pointAccAbi n) F
  clob := gpClob
  frame := F
  pol := pointAccPol n
  outReg := "%rdi"
  ref := pointAccRef P
  val := pointAccVal n
  events := pointAddAcc_events P
  abiValOf_val sa := abiValOf_redLayout (abiValOf_pointAcc n sa)
  regArr := by rfl
  ref_read := pointAcc_ref_read P
  ref_kinds := pointAcc_ref_kinds P
  kinds_eq := rfl
  arity := rfl
  args_nodup := (by decide : ["%rdi", "%rsi"].Nodup)
  pubWords := rfl
  result := rfl
  bounds := rfl
  regions_nodup := by simp [redLayout, pointAccAbi, AbiLayout.regions, AbiArg.region]
  regions_ro := by simp [redLayout, pointAccAbi, AbiLayout.regions, AbiArg.region, isResRegion]
  frameHi := (by decide : (-8 : Int) ≤ -8)
  out_region := by simp [redLayout, pointAccAbi, AbiLayout.regions, AbiArg.region]
  out_fit := hn
  wins := by simp [pointAccPol]
  result_regs := by simp [redLayout, pointAccAbi, resultRegs, abiRegs]
  frame_fit := redLayout_frame_fit hF

/-- The check of the kernel `name`: a hypothesis of the linked function, which the emitter
    evaluates. -/
def pointAccCheck (name : String) : Bool :=
  frameCheck (pointAccAbi n) (nfAbiNames name (pointAccAbi n)) (NFProg.ofCom (pointAddAcc P))
    (pointAccPol n) gpClob

/-- The frame size in bytes of the compiled code of the kernel `name`. -/
def pointAccFrame (name : String) : Nat :=
  codeFrame (pointAccAbi n) (nfAbiNames name (pointAccAbi n)) (NFProg.ofCom (pointAddAcc P))

variable {P}

/-- The record at the computed frame passes its check when `pointAccCheck` holds. -/
theorem pointAcc_check {name : String} (hn : 8 * (3 * n) ≤ 2 ^ 64)
    (h : pointAccCheck P name = true) :
    (pointAccData P name hn (pointAccFrame P name) (fit_of_frameCheck h)).check = true :=
  ProgKernelData.check_of_frameCheck (σ := pointAccAbi n) rfl rfl h

/-- The parameters of the layout `pointAccAbi`: two arrays of `3 * n` words. -/
theorem pointAcc_ins (n : Nat) :
    layoutIns (pointAccAbi n) = [("RDI", .words (3 * n)), ("RSI", .words (3 * n))] := by
  simp only [layoutIns, pointAccAbi, List.map_cons, List.map_nil, List.mapIdx_cons,
    List.mapIdx_nil, Hax.insArrArgs]
  simp only [String.Slice.toString_eq, List.cons.injEq, Prod.mk.injEq, and_true]
  decide +kernel

/-- **The linked function of the point addition** over two arrays. -/
def pointAccKernel {name : String} (hn : 8 * (3 * n) ≤ 2 ^ 64)
    (h : pointAccCheck P name = true) : LinkedFn :=
  (pointAccData P name hn (pointAccFrame P name) (fit_of_frameCheck h)).abiKernel
    (pointAcc_check hn h)

/-- The linked function of the point addition meets its contract. -/
theorem pointAccKernel_meets {name : String} (hn : 8 * (3 * n) ≤ 2 ^ 64)
    (h : pointAccCheck P name = true) : (pointAccKernel hn h).Meets :=
  TemplateKernelData.meets_abi (pointAcc_check hn h)

/-- The linked function of the point addition is a linked kernel. -/
theorem pointAccKernel_linked {name : String} (hn : 8 * (3 * n) ≤ 2 ^ 64)
    (h : pointAccCheck P name = true) : LinkedKernel (pointAccKernel hn h) :=
  TemplateKernelData.linked_abi (po := "RDI")
    (ins := [("RDI", .words (3 * n)), ("RSI", .words (3 * n))]) (pointAcc_check hn h)
    ((layoutIns_redLayout _ _).trans (pointAcc_ins n)) (by rfl) (by simp [pointAccData])
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl) rfl

/-- **The meaning of the linked function on Montgomery limbs**: at arrays that hold `J1` and
    `J2`, it returns an array that holds their Jacobian sum `jacAddGen`. -/
theorem pointAccKernel_sem [Fact P.p.Prime] {name : String} (hn : 8 * (3 * n) ≤ 2 ^ 64)
    (h : pointAccCheck P name = true) (A Q : Fin (3 * n) → BitVec 64) (J1 J2 : Jac P.p)
    (h1 : Holds P A J1) (h2 : Holds P Q J2) :
    ∃ R : Fin (3 * n) → BitVec 64,
      (pointAccKernel hn h).sem [Haxc.arrVal A, Haxc.arrVal Q] = some (Haxc.arrVal R)
        ∧ Holds P R (jacAddGen J1.1 J1.2.1 J1.2.2 J2.1 J2.2.1 J2.2.2) := by
  refine ⟨(pointAddAcc P).denote (.cons Q (.cons A .nil)), ?_,
    pointAddAcc_denote P (by omega) Q A J1 J2 h1 h2⟩
  have hs : (pointAccKernel hn h).sem = fun vals => (pointAccRef P vals).map Haxc.arrVal := rfl
  have hd : ∀ a : Fin (3 * n) → BitVec 64, dec (.arr (3 * n) (.word 64)) (Haxc.arrVal a) = some a :=
    fun a => by
      rw [FieldWideDecl.arrVal_eq_wordsOf]
      exact FieldWideDecl.dec_wordsOf a
  rw [hs]
  simp only [pointAccRef, hd, Option.bind_some, Option.map_some]

end Kernel

/-- The check of the P-256 instance of the addition over two arrays; the emitter evaluates it. -/
def p256AccCheck : Bool := pointAccCheck Mont4Instances.p256 "p256_jacAddAcc"

end CatCrypt.Crypto.SecureCompilation.HashTemplate.PointAdd
