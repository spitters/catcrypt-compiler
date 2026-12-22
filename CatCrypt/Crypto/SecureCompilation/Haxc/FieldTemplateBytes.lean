/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.BackHalf
public import CatCrypt.Crypto.SecureCompilation.Haxc.FieldRouteUnsat

/-!
# Field programs at the bytes, over the template record

A field program `c` that a template `T : FieldTemplate n` routes to a straight-line program
over word arrays, compiled by the region back half `compileRegion` under the layout
`fieldAbi m n` of its arity `m`: from every machine state whose operand arrays hold the limbs
`T.encL` of the operands, the decoded bytes halt in a state from which the layout reads back
`n` words holding the limbs `T.enc` of the value of `c`.

## Main results

* `template_correct_bytes`: the statement for every template and every arity.
* `template_correct_bytes_of_denote`: the same on any program that denotes what the routed
  program denotes, such as the output of an optimisation pass on it.
* `template2_correct_bytes`: two operands, with one hypothesis per operand array.
* `mont_correct_bytes`, `solinas_correct_bytes`, `unsat_correct_bytes`: the Montgomery arm,
  the arm of the moduli `2^k - c` and the unsaturated arm, for every parameter record.
* `mont2_correct_bytes`, `solinas2_correct_bytes`, `unsat2_correct_bytes`: the same arms at
  two operands.
* `Op2`, `op2_correct_bytes`: the product, square, sum and difference, covered by the three
  arms (`Op2.goodVB`, `Op2.goodLB`, `Op2.goodUB`), at the bytes for every template.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FieldTemplateBytes

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.MultiBlockLowering
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont (LimbParams enc)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Solinas (SolinasParams)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.UnsatField (FieldReprTemplate)
open CatCrypt.Crypto.SecureCompilation.Algebraic
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbsSolinas (GoodLB lowerOpL)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldRoute
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldRouteUnsat
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (wordsFn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)

/-! ## 1. Every template -/

/-- **The bytes return the limbs `l`**: they decode to a program that halts from `sa` in a
    state from which the layout `σ` reads back `n` words whose limbs are `l`. -/
abbrev ReturnsLimbs {n : Nat} (σ : AbiLayout) (bytes : List (BitVec 8)) (sa : AState)
    (l : ListDenote (Mont.Rn n)) : Prop :=
  ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
    ∧ ∃ arr : Fin n → BitVec 64, σ.ResultOf sa sa' (arrVal arr) ∧ arrLimbs arr n 0 = l

/-- **A program denoting a routed field program, at the bytes.** For a field program `c` that
    the template `T` routes to `rp`, the straight-line program `cj` of `rp`, a program `q` that
    denotes what `cj` denotes and a result `(P', bytes)` of `compileRegion` on `q` under the
    layout of the arity of `c`: from every machine state `sa` satisfying the layout's regions
    whose operand arrays hold the limbs of the values of `V`, the bytes return the limbs of
    the value of `c`. -/
theorem template_correct_bytes_of_denote {n : Nat} (T : FieldTemplate n)
    {Γ : Ctxt fieldDialect} (c : Com fieldDialect Γ (.fp T.p))
    {rp : RouteProg (arrCtx n Γ ++ [arrTy n]) (arrTy n)} (hr : T.route c = some rp)
    {cj : Com jasminDialect (arrCtx n Γ ++ [arrTy n]) (arrTy n)}
    (hcj : rp.com.toCom? = some cj)
    {q : NFProg jasminDialect (arrCtx n Γ ++ [arrTy n]) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom cj).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi Γ.length n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi Γ.length n).Regions sa) (V : Valuation Γ)
    (hV : arrFlat (opVals n sa Γ) = flatVal (fun {t} x => T.encL (t := t) x) V) :
    ReturnsLimbs (fieldAbi Γ.length n) bytes sa (T.enc (c.denote V)) := by
  have hd : rp.denote (abiValN n sa Γ) = cj.denote (abiValN n sa Γ) := by
    rw [RouteProg.denote, ComL.eq_comToComL_of_toCom? hcj]
    exact NFProgToComL.comToComL_denote cj _
  have hv : q.denote 0 (abiValN n sa Γ) = some (.cons (rp.denote (abiValN n sa Γ)) .nil) := by
    rw [hq, hd, NFProg.denote_ofCom]
  obtain ⟨prog, sa', hdec, hh, hR, -⟩ :=
    compileRegion_correct_wide h sa _ (abiValOf_fieldAbi n sa Γ) hreg 0 hv rfl
  exact ⟨prog, sa', hdec, hh, _, hR, T.route_abi_denote hr sa V hV⟩

/-- **A routed field program at the bytes**: `template_correct_bytes_of_denote` at the
    straight-line program `cj` itself. -/
theorem template_correct_bytes {n : Nat} (T : FieldTemplate n) {Γ : Ctxt fieldDialect}
    (c : Com fieldDialect Γ (.fp T.p))
    {rp : RouteProg (arrCtx n Γ ++ [arrTy n]) (arrTy n)} (hr : T.route c = some rp)
    {cj : Com jasminDialect (arrCtx n Γ ++ [arrTy n]) (arrTy n)}
    (hcj : rp.com.toCom? = some cj) (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi Γ.length n) a (NFProg.ofCom cj) = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi Γ.length n).Regions sa) (V : Valuation Γ)
    (hV : arrFlat (opVals n sa Γ) = flatVal (fun {t} x => T.encL (t := t) x) V) :
    ReturnsLimbs (fieldAbi Γ.length n) bytes sa (T.enc (c.denote V)) :=
  template_correct_bytes_of_denote T c hr hcj (fun _ => rfl) a h sa hreg V hV

/-- The operand arrays of a binary field program hold the limbs of `x` and `y` when the arrays
    at `%rdx` and `%rsi` do. -/
theorem arrFlat_opVals2 {n : Nat} (T : FieldTemplate n) (sa : AState) (x y : ZMod T.p)
    (hx : arrLimbs (wordsFn sa (sa.regs "%rdx") n) n 0 = T.enc x)
    (hy : arrLimbs (wordsFn sa (sa.regs "%rsi") n) n 0 = T.enc y) :
    arrFlat (opVals n sa [.fp T.p, .fp T.p])
      = flatVal (fun {t} x => T.encL (t := t) x) (.cons x (.cons y .nil)) := by
  change hvAppend _ (hvAppend _ .nil) = hvAppend (T.encL (t := .fp T.p) x)
    (hvAppend (T.encL (t := .fp T.p) y) .nil)
  rw [T.encL_fp, T.encL_fp, ← hx, ← hy]
  rfl

/-- **A binary field program at the bytes**, for every template: `x` is read at `%rdx`, `y` at
    `%rsi`, and the program compiled is any `q` that denotes the routed program. -/
theorem template2_correct_bytes {n : Nat} (T : FieldTemplate n)
    (c : Com fieldDialect [.fp T.p, .fp T.p] (.fp T.p))
    {rp : RouteProg (ctx2 n T.p) (arrTy n)} (hr : T.route c = some rp)
    {cj : Com jasminDialect (ctx2 n T.p) (arrTy n)} (hcj : rp.com.toCom? = some cj)
    {q : NFProg jasminDialect (ctx2 n T.p) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom cj).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi2 n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi2 n).Regions sa) (x y : ZMod T.p)
    (hx : arrLimbs (wordsFn sa (sa.regs "%rdx") n) n 0 = T.enc x)
    (hy : arrLimbs (wordsFn sa (sa.regs "%rsi") n) n 0 = T.enc y) :
    ReturnsLimbs (fieldAbi2 n) bytes sa (T.enc (c.denote (.cons x (.cons y .nil)))) :=
  template_correct_bytes_of_denote T c hr hcj hq a h sa hreg _ (arrFlat_opVals2 T sa x y hx hy)

/-- The square `x * x` as a program of one operand at the modulus `p`. -/
def sqr1Prog (p : Nat) : Com fieldDialect [.fp p] (.fp p) :=
  .var ⟨.fieldSquare p, rfl, .cons .here .nil⟩ (.ret .here)

/-- **The square of one operand at the bytes**, for every template: `x` is read at `%rsi`, and
    the program compiled is any `q` that denotes the routed program. -/
theorem sqr1_correct_bytes {n : Nat} (T : FieldTemplate n)
    {rp : RouteProg (arrCtx n [.fp T.p] ++ [arrTy n]) (arrTy n)}
    (hr : T.route (sqr1Prog T.p) = some rp)
    {cj : Com jasminDialect (arrCtx n [.fp T.p] ++ [arrTy n]) (arrTy n)}
    (hcj : rp.com.toCom? = some cj)
    {q : NFProg jasminDialect (arrCtx n [.fp T.p] ++ [arrTy n]) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom cj).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi 1 n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi 1 n).Regions sa) (x : ZMod T.p)
    (hx : arrLimbs (wordsFn sa (sa.regs "%rsi") n) n 0 = T.enc x) :
    ReturnsLimbs (fieldAbi 1 n) bytes sa (T.enc (x * x)) := by
  refine template_correct_bytes_of_denote T (sqr1Prog T.p) hr hcj hq a h sa hreg (.cons x .nil) ?_
  change hvAppend _ .nil = hvAppend (T.encL (t := .fp T.p) x) .nil
  rw [T.encL_fp, ← hx]
  rfl

/-! ## 2. The three arms -/

/-- **The Montgomery arm at the bytes**, for every parameter record and every
    program accepted by the coverage decision `GoodVB`: the program compiled is any `q` that
    denotes the limb program of `c`. -/
theorem mont_correct_bytes {n : Nat} (P : LimbParams n) (hn : n < 2 ^ 64)
    {Γ : Ctxt fieldDialect} (c : Com fieldDialect Γ (.fp P.p)) (hc : GoodVB P c = true)
    {q : NFProg jasminDialect (arrCtx n Γ ++ [arrTy n]) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom (fieldCom P c)).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi Γ.length n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi Γ.length n).Regions sa) (V : Valuation Γ)
    (hV : arrFlat (opVals n sa Γ) = flatVal (fun {t} x => encL P (t := t) x) V) :
    ReturnsLimbs (fieldAbi Γ.length n) bytes sa (enc P (c.denote V)) :=
  template_correct_bytes_of_denote (montTemplate P hn) c
    ((compileField_eq P c).trans (ite_eq_left hc))
    (ComL.toCom?_comToComL _) hq a h sa hreg V hV

/-- **The Montgomery arm at the bytes, two operands**: `x` is read at `%rdx`
    and `y` at `%rsi`. -/
theorem mont2_correct_bytes {n : Nat} (P : LimbParams n) (hn : n < 2 ^ 64)
    (c : Com fieldDialect [.fp P.p, .fp P.p] (.fp P.p)) (hc : GoodVB P c = true)
    {q : NFProg jasminDialect (ctx2 n P.p) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom (fieldCom P c)).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi2 n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi2 n).Regions sa) (x y : ZMod P.p)
    (hx : arrLimbs (wordsFn sa (sa.regs "%rdx") n) n 0 = enc P x)
    (hy : arrLimbs (wordsFn sa (sa.regs "%rsi") n) n 0 = enc P y) :
    ReturnsLimbs (fieldAbi2 n) bytes sa (enc P (c.denote (.cons x (.cons y .nil)))) :=
  template2_correct_bytes (montTemplate P hn) c
    ((compileField_eq P c).trans (ite_eq_left hc))
    (ComL.toCom?_comToComL _) hq a h sa hreg x y hx hy

/-- **The arm of the moduli `2^k - c` at the bytes**, for every parameter record and every
    program accepted by the coverage decision `GoodLB`: the program compiled is any `q` that
    denotes the limb program of `c`. -/
theorem solinas_correct_bytes {n : Nat} (S : SolinasParams n) (hn : n < 2 ^ 64)
    {Γ : Ctxt fieldDialect} (c : Com fieldDialect Γ (.fp (Solinas.p S)))
    (hc : GoodLB S c = true)
    {q : NFProg jasminDialect (arrCtx n Γ ++ [arrTy n]) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom (fieldComOf (lowerOpL S) c)).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi Γ.length n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi Γ.length n).Regions sa) (V : Valuation Γ)
    (hV : arrFlat (opVals n sa Γ)
      = flatVal (fun {t} x => FieldToJasminLimbsSolinas.encL S (t := t) x) V) :
    ReturnsLimbs (fieldAbi Γ.length n) bytes sa (Solinas.enc S (c.denote V)) :=
  template_correct_bytes_of_denote (solinasTemplate S hn) c
    ((compileFieldS_eq S c).trans (ite_eq_left hc))
    (ComL.toCom?_comToComL _) hq a h sa hreg V hV

/-- **The arm of the moduli `2^k - c` at the bytes, two operands**: `x` is read at `%rdx`
    and `y` at `%rsi`. -/
theorem solinas2_correct_bytes {n : Nat} (S : SolinasParams n) (hn : n < 2 ^ 64)
    (c : Com fieldDialect [.fp (Solinas.p S), .fp (Solinas.p S)] (.fp (Solinas.p S)))
    (hc : GoodLB S c = true)
    {q : NFProg jasminDialect (ctx2 n (Solinas.p S)) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom (fieldComOf (lowerOpL S) c)).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi2 n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi2 n).Regions sa) (x y : ZMod (Solinas.p S))
    (hx : arrLimbs (wordsFn sa (sa.regs "%rdx") n) n 0 = Solinas.enc S x)
    (hy : arrLimbs (wordsFn sa (sa.regs "%rsi") n) n 0 = Solinas.enc S y) :
    ReturnsLimbs (fieldAbi2 n) bytes sa (Solinas.enc S (c.denote (.cons x (.cons y .nil)))) :=
  template2_correct_bytes (solinasTemplate S hn) c
    ((compileFieldS_eq S c).trans (ite_eq_left hc))
    (ComL.toCom?_comToComL _) hq a h sa hreg x y hx hy

/-- **The unsaturated arm at the bytes**, for every parameter record and every
    program accepted by the coverage decision `GoodUB`: the program compiled is any `q` that
    denotes the limb program of `c`. -/
theorem unsat_correct_bytes (T : FieldReprTemplate) (hT : unsatCert T = true)
    {Γ : Ctxt fieldDialect} (c : Com fieldDialect Γ (.fp T.P.p)) (hc : GoodUB T.P.p c = true)
    {q : NFProg jasminDialect (arrCtx T.P.n Γ ++ [arrTy T.P.n]) [arrTy T.P.n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom (fieldComOf (lowerOpU T) c)).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi Γ.length T.P.n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi Γ.length T.P.n).Regions sa) (V : Valuation Γ)
    (hV : arrFlat (opVals T.P.n sa Γ) = flatVal (fun {t} x => encLU T (t := t) x) V) :
    ReturnsLimbs (fieldAbi Γ.length T.P.n) bytes sa (encU T (c.denote V)) :=
  template_correct_bytes_of_denote (reprTemplate T hT) c (ite_eq_left hc)
    (ComL.toCom?_comToComL _) hq a h sa hreg V hV

/-- **The unsaturated arm at the bytes, two operands**: `x` is read at `%rdx`
    and `y` at `%rsi`. -/
theorem unsat2_correct_bytes (T : FieldReprTemplate) (hT : unsatCert T = true)
    (c : Com fieldDialect [.fp T.P.p, .fp T.P.p] (.fp T.P.p)) (hc : GoodUB T.P.p c = true)
    {q : NFProg jasminDialect (ctx2 T.P.n T.P.p) [arrTy T.P.n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom (fieldComOf (lowerOpU T) c)).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi2 T.P.n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi2 T.P.n).Regions sa) (x y : ZMod T.P.p)
    (hx : arrLimbs (wordsFn sa (sa.regs "%rdx") T.P.n) T.P.n 0 = encU T x)
    (hy : arrLimbs (wordsFn sa (sa.regs "%rsi") T.P.n) T.P.n 0 = encU T y) :
    ReturnsLimbs (fieldAbi2 T.P.n) bytes sa (encU T (c.denote (.cons x (.cons y .nil)))) :=
  template2_correct_bytes (reprTemplate T hT) c (ite_eq_left hc)
    (ComL.toCom?_comToComL _) hq a h sa hreg x y hx hy

/-! ## 3. The four binary operations -/

/-- The product, the square, the sum and the difference, as operations of two operands. -/
inductive Op2
  /-- The product `x * y`. -/
  | mul
  /-- The square `x * x`; the operand `y` is not read. -/
  | sqr
  /-- The sum `x + y`. -/
  | add
  /-- The difference `x - y`. -/
  | sub

/-- The field program of an operation over `[x, y]` at the modulus `p`. -/
def Op2.prog (p : Nat) : Op2 → Com fieldDialect [.fp p, .fp p] (.fp p)
  | .mul => mulProg p
  | .sqr => .var ⟨.fieldSquare p, rfl, .cons .here .nil⟩ (.ret .here)
  | .add => addProg p
  | .sub => .var ⟨.fSub p, rfl, .cons .here (.cons (.there .here) .nil)⟩ (.ret .here)

/-- The value of an operation in `ZMod p`. -/
def Op2.eval {p : Nat} : Op2 → ZMod p → ZMod p → ZMod p
  | .mul, x, y => x * y
  | .sqr, x, _ => x * x
  | .add, x, y => x + y
  | .sub, x, y => x - y

/-- The program of an operation denotes its value. -/
theorem Op2.prog_denote (p : Nat) (o : Op2) (x y : ZMod p) :
    (o.prog p).denote (.cons x (.cons y .nil)) = o.eval x y := by
  cases o <;> rfl

/-- Every Montgomery record covers the four operations. -/
theorem Op2.goodVB {n : Nat} (P : LimbParams n) (o : Op2) : GoodVB P (o.prog P.p) = true := by
  cases o <;> simp [prog, mulProg, addProg, GoodVB, opGoodB]

/-- Every record of a modulus `2^k - c` covers the four operations. -/
theorem Op2.goodLB {n : Nat} (S : SolinasParams n) (o : Op2) :
    GoodLB S (o.prog (Solinas.p S)) = true := by
  cases o <;> simp [prog, mulProg, addProg, GoodLB, FieldToJasminLimbsSolinas.opGoodLB]

/-- Every modulus of the unsaturated arm covers the four operations. -/
theorem Op2.goodUB (p : Nat) (o : Op2) : GoodUB p (o.prog p) = true := by
  cases o <;> simp [prog, mulProg, addProg, GoodUB, opGoodUB]

/-- **An operation at the bytes**, for every template: `template2_correct_bytes` at the program
    of `o`, with the value `o.eval x y`. -/
theorem op2_correct_bytes {n : Nat} (T : FieldTemplate n) (o : Op2)
    {rp : RouteProg (ctx2 n T.p) (arrTy n)} (hr : T.route (o.prog T.p) = some rp)
    {cj : Com jasminDialect (ctx2 n T.p) (arrTy n)} (hcj : rp.com.toCom? = some cj)
    {q : NFProg jasminDialect (ctx2 n T.p) [arrTy n]}
    (hq : ∀ W, q.denote 0 W = (NFProg.ofCom cj).denote 0 W)
    (a : AbiNames) {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi2 n) a q = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi2 n).Regions sa) (x y : ZMod T.p)
    (hx : arrLimbs (wordsFn sa (sa.regs "%rdx") n) n 0 = T.enc x)
    (hy : arrLimbs (wordsFn sa (sa.regs "%rsi") n) n 0 = T.enc y) :
    ReturnsLimbs (fieldAbi2 n) bytes sa (T.enc (o.eval x y)) := by
  rw [← o.prog_denote]
  exact template2_correct_bytes T _ hr hcj hq a h sa hreg x y hx hy

/-- The statement of `FieldBytes.field_correct_bytes` is `mont2_correct_bytes` at the product and
    its own limb program. -/
example {n : Nat} (P : LimbParams n) (hn : n < 2 ^ 64) (a : AbiNames)
    {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (fieldAbi2 n) a (NFProg.ofCom (fieldCom P (mulProg P.p)))
      = some (P', bytes))
    (sa : AState) (hreg : (fieldAbi2 n).Regions sa) (x y : ZMod P.p)
    (hx : arrLimbs (wordsFn sa (sa.regs "%rdx") n) n 0 = enc P x)
    (hy : arrLimbs (wordsFn sa (sa.regs "%rsi") n) n 0 = enc P y) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ ∃ arr : Fin n → BitVec 64, (fieldAbi2 n).ResultOf sa sa' (arrVal arr)
        ∧ arrLimbs arr n 0 = enc P (x * y) :=
  mont2_correct_bytes P hn _ (Op2.goodVB P .mul) (fun _ => rfl) a h sa hreg x y hx hy

end CatCrypt.Crypto.SecureCompilation.Haxc.FieldTemplateBytes
