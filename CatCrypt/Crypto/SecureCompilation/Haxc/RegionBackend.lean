/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCodeCt

/-!
# The region back half with the gate at the frame renaming

The stages of the back half after the narrow-word stages (`regionBack`) and the region back
half (`compileRegion`), with the gate `regionCoB`, `calleeCtB` taken at the export the gate
checks (`regionGateExp`) under its side conditions (`regionGateOkB`). The stages before the
gate, the gate itself and their theorems at the webs of the export are in
`Haxc.RegionGate`; the theorems at the frame renaming are in `RegionFrameCode`,
`RegionFrameCodeCo` and `RegionFrameCodeCt`.

## Main definitions

* `regionBack`: the stages after the narrow-word stages.
* `compileRegion`: the back half: the gate `regionExportableB`, the narrow-word stages
  `narrowPrep` (widening of narrow words, mask elimination, dead-binding elimination), then
  `regionBack` on the widened program.
* `narrowArrB`: the array types of narrow words.

## Main results

* `regionBack_spec`: the checks a result of `regionBack` passed, at the export the gate
  checks, with the side conditions `regionFrameOkB` of the frame renaming.
* `regionBack_correct`: for a result `(P, bytes)` of `regionBack σ a p`, from every
  entry state satisfying `σ.Regions`, at every valuation the layout reads off it at which
  `p` denotes a value at some fuel, the bytes decode to a program that halts on the machine
  in a state from which `σ` reads back that value, with the entry stack register, the entry
  System V callee-saved registers and the entry bytes outside the stack words and the
  pointer regions.
* `abiValOf_widen`, `denVal_wideTy_transTy`: a valuation the layout reads holds 64-bit
  words, so the layout reads its widening; the widened value of a result other than a narrow
  array is its value.
* `compileRegion_eq_some`, `compileRegion_spec`: a result of `compileRegion` is a result of
  `regionBack` on the widened program, with the checks it passed.
* `compileRegion_correct_saved`: `regionBack_correct` through the narrow-word stages, at
  the widened valuation `mapVal V` (narrow arguments in 64-bit slots with zero high bits)
  and the widened result; `compileRegion_correct` is the statement without the
  callee-saved registers.
* `compileRegion_correct_wide_saved`, `compileRegion_correct_wide`: the same statement as
  `regionBack_correct` for `compileRegion` at a valuation of 64-bit words and a result
  other than a narrow array, with and without the callee-saved registers.
* `compileRegion_wide`, `compileRegion_ctx`: over a context (and result type) of 64-bit
  words, the back half runs on the widened program carried back to them, which denotes the
  (widened) denotation of the source.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.ComLevelCheck (Labels)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (RunSafe)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun (runA)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (AccessIn)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode (regionGateExp regionGateOkB
  regionFrameOkB regionCo_bytes_of_frame)

/-- **The stages of the back half after the narrow-word stages**, on a program with one
    result, a word array or a
    register: the region legalisation `legalizeRegion` (the identity), then, on the legalised
    program, the test `regionExportableB` on a program without `call` (`NFProg.callFree`),
    the export `exportR`, its webs `regionWebsAt` at the result buffer
    `regionWebsEx σ exportReg`, the allocated program with its allocation certificate
    `regionLprogC`, the printed program `printedLprog`, the two-address gate on its first
    function body, the gated encoder, and the gate on the printed body: the side conditions
    `regionGateOkB` of the export the gate checks, `regionGateExp` (the webs at the frame
    renaming of the allocation), the check `regionCoB` of the reference of that export
    against the printed body at the certificate and the constant-time check `regionCtB`; the
    printed program and the bytes, or `none` when a stage declines or a check refuses.

    A program with a `call` is compiled when `regionCallee` finds its callee among the
    linked functions `linked`: every stage is then taken at that callee (the webs at the
    array positions and result lengths of its symbols, the allocation `calleeAlloc`, the gate
    at the webs themselves, `regionCoB` with its two conjuncts on a calling body, the bytes
    `calleeBytes` of the function followed by the code of the callee, and `calleeCtB`, the
    constant-time decision with a call on the program of the function). The two arms run the
    same stages; without a callee each stage is taken at no table. The result of a calling
    body is gated and is covered by no correctness theorem: `regionBack_spec` and
    `regionBack_correct` are stated at no linked function, where the program has no `call`.
    Without linked functions, and on every program without `call` (`regionBack_of_callFree`),
    the stages are those of the first paragraph. -/
def regionBack (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData := []) :
    Option (Lprog × List (BitVec 8)) :=
  if regionExportableB (legalizeRegion p) = true then
    match exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 with
    | some r0 =>
        match regionCallee linked (legalizeRegion p) r0.code with
        | some callee =>
            let r := regionWebsAt (regionWebsEx σ exportReg) callee r0
            let g := regionGateExp a callee t r
            match regionLprogC a (legalizeRegion p) callee (regionWebsEx σ exportReg) with
            | some (P, cert) =>
                regionEncode P (fun b =>
                    regionGateOkB σ a callee t r
                      && regionCoB σ exportReg b t g.code g.res cert callee a.fname
                      && calleeCtB σ exportReg callee b t g.code g.res cert)
                  callee
            | none => none
        | none => none
    | none => none
  else none

/-- The public relation of the bytes of the legalised program is that of the program. -/
theorem regionBytePub_legalizeRegion (σ : AbiLayout) (fuel : Nat) {Γ : Ctxt jasminDialect}
    {t : JasminTy} (p : NFProg jasminDialect Γ [t]) (L : Labels Γ) (Pre : AState → Prop) :
    RegionBytePub σ fuel (legalizeRegion p) L Pre = RegionBytePub σ fuel p L Pre := by
  unfold RegionBytePub
  simp only [legalizeRegion_denoteAt]

/-- **On a program without `call` the back half does not read the linked functions.** -/
theorem regionBack_of_callFree (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} (h : p.callFree = true)
    (linked : List CalleeData) : regionBack σ a p linked = regionBack σ a p := by
  unfold regionBack
  simp only [regionCallee_of_callFree (legalizeRegion_callFree h)]

/-- Every result of `regionBack` on `p` comes from a legalised program `legalizeRegion p`
    that passes `regionExportableB`, with an export `r0`, the export `r` the gate checks (its
    webs at the result buffer `regionWebsEx σ exportReg` under the frame renaming,
    `regionGateExp`), and a printed body whose gated encoder's bytes are the result's bytes,
    and an allocation certificate `cert` of `regionLprogC`, such that `r` passes `regionCoB`
    against the printed body at `cert`, the printed body passes the constant-time check
    `regionCtB` at `cert`, and the webs pass the side conditions `regionFrameOkB` of the
    frame renaming. -/
theorem regionBack_spec {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBack σ a p = some (P, bytes)) :
    regionExportableB (legalizeRegion p) = true ∧ ∃ r0 r b cert,
      exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
      ∧ r = regionGateExp a none t (regionWebsAt (regionWebsEx σ exportReg) none r0)
      ∧ X86Backend.LprogBytes.encodeLfundefBytesChecked b = some bytes
      ∧ regionCoB σ exportReg b t r.code r.res cert = true
      ∧ regionCtB σ exportReg b t r.code r.res cert = true
      ∧ regionFrameOkB σ a none t (regionWebsAt (regionWebsEx σ exportReg) none r0) = true
      ∧ ∃ P0, regionLprogC a (legalizeRegion p) none (regionWebsEx σ exportReg)
        = some (P0, cert) := by
  unfold regionBack at h
  split at h
  · rename_i hB
    split at h
    · rename_i r hr
      split at h
      · rename_i callee hc
        obtain rfl := regionCallee_nil hc
        split at h
        · rename_i P0 cert hP
          obtain ⟨b, hbs, hg⟩ := regionEncode_spec h
          simp only [Bool.and_eq_true] at hg
          refine ⟨hB, r, _, b, cert, hr, rfl, hbs, ?_, hg.2, hg.1.1, P0, hP⟩
          rw [← regionCoB_none_fn σ exportReg b t _ _ cert a.fname]
          exact hg.1.2
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Correctness of the back half on a region-exported program.** For a result
    `(P, bytes)` of `regionBack σ a p`: from every entry state `sa` satisfying
    `σ.Regions`, at every valuation `V` that `σ` reads off `sa` at which `p` denotes `v` at
    some fuel, the bytes decode to a program that halts on the machine from `sa` in a state
    `sa'` from which `σ` reads back the source value of the result, a word array or a
    register. The stack register of `sa'` holds its value in `sa`, and the memory of `sa'`
    agrees with that of `sa` at every byte outside the stack words `%rsp + o`,
    `frameLo ≤ o ≤ frameHi`, and outside the words of each pointer region of `σ`, at the
    registers of `sa`. The last conjunct, a run of the address machine at some body and fuel,
    does not relate that body to the bytes and states nothing of their accesses. -/
theorem regionBack_correct {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBack σ a p = some (P, bytes))
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ body frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  obtain ⟨hB, r0, r, b, cert, hr, rfl, hb, hco, -, hok, -⟩ := regionBack_spec h
  rw [← legalizeRegion_denote] at hv
  obtain ⟨prog, sa', hd, hh, hR, hsp, hcs, hkeep, hA⟩ :=
    regionCo_bytes_of_frame (regionExportableB_sound hB) (regionExp_webs _ hr) hok hco sa V hV
      hreg fuel hv
  exact ⟨prog, sa', by rw [X86Backend.LprogBytes.encodeLfundefBytesChecked_eq hb]; exact hd,
    hh, hR, hsp, hcs, hkeep, b, hA⟩

/-! ## The narrow-word stages and the region back half -/

/-- The array types of narrow words: a stack array of `8`-, `16`- or `32`-bit words. -/
def narrowArrB : JasminTy → Bool
  | .stackArr w _ => VIR.NarrowWords.narrowB w
  | _ => false

/-- **The value of a widened result is the value of the result** at every type other than an
    array of narrow words: a register keeps its natural number under zero extension, and the
    widening fixes every other type. -/
theorem denVal_wideTy_transTy {t : JasminTy} (ht : narrowArrB t = false) (x : ⟦t⟧) :
    denVal (VIR.NarrowWords.wideTy t) (VIR.NarrowWords.transTy x) = denVal t x := by
  cases t with
  | reg w =>
      simp only [VIR.NarrowWords.wideTy, VIR.NarrowWords.transTy, denVal, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (VIR.NarrowWords.le_wideW w)))]
  | stackArr w n =>
      have hw : VIR.NarrowWords.wideW w = w := VIR.NarrowWords.wideW_of_not ht
      have he : VIR.NarrowWords.wideTy (.stackArr w n) = .stackArr w n := by
        change JasminTy.stackArr (VIR.NarrowWords.wideW w) n = _
        rw [hw]
      have key : ∀ (t' : JasminTy) (e : t' = .stackArr w n) (y : ⟦t'⟧), y ≍ x →
          denVal t' y = denVal (.stackArr w n) x := by
        intro t' e
        subst e
        intro y hy
        obtain rfl := eq_of_heq hy
        rfl
      exact key _ he _ (VIR.NarrowWords.transTy_heq_of_wide he x)
  | inlineInt => rfl
  | bool => rfl

/-- The parameter index of a variable is that of the variable under one more binding. -/
private theorem exportCertArgIdx_there {Γ : Ctxt jasminDialect} {s t : JasminTy}
    (v : Ctxt.Var Γ t) :
    X86Backend.ExportCertEntry.argIdx (Ctxt.Var.there (s := s) v) =
      X86Backend.ExportCertEntry.argIdx v := by
  have := VIR.JasminLsemSimulation.varIndex_lt v
  simp only [X86Backend.ExportCertEntry.argIdx, List.length_cons, varIndex] at this ⊢
  omega

/-- The ABI reading of a valuation of a longer context reads its tail. -/
theorem abiValOf_tail {σ : AbiLayout} {sa : AState} {Γ : Ctxt jasminDialect} {s : JasminTy}
    {x : ⟦s⟧} {V : Ctxt.Valuation Γ}
    (h : AbiValOf σ sa (Γ := s :: Γ) (.cons x V)) : AbiValOf σ sa V :=
  ⟨fun v => by
      have hv := h.arg (Ctxt.Var.there (s := s) v)
      rw [exportCertArgIdx_there] at hv
      exact hv,
    fun v => by
      have hv := h.reg (Ctxt.Var.there (s := s) v)
      rw [exportCertArgIdx_there] at hv
      exact hv,
    fun v => by
      have hv := h.arr (Ctxt.Var.there (s := s) v)
      rw [exportCertArgIdx_there] at hv
      exact hv⟩

/-- **A context the layout reads holds 64-bit words only**: the widening fixes it. -/
theorem map_wideTy_of_abiValOf {σ : AbiLayout} {sa : AState} :
    {Γ : Ctxt jasminDialect} → (V : Ctxt.Valuation Γ) → AbiValOf σ sa V →
      Γ.map VIR.NarrowWords.wideTy = Γ
  | [], _, _ => rfl
  | s :: Γ, .cons x V, h => by
      have ht : VIR.NarrowWords.wideTy s = s := by
        cases s with
        | reg w =>
            obtain ⟨_, -, -, rfl, -⟩ := h.reg (Ctxt.Var.here (Γ := Γ))
            rfl
        | stackArr w n =>
            obtain ⟨_, -, -, rfl, -⟩ := h.arr (Ctxt.Var.here (Γ := Γ))
            rfl
        | inlineInt => rfl
        | bool => rfl
      change VIR.NarrowWords.wideTy s :: Γ.map VIR.NarrowWords.wideTy = s :: Γ
      rw [ht, map_wideTy_of_abiValOf V (abiValOf_tail h)]

/-- **The ABI reading of the widened valuation.** A valuation the layout reads off a state is
    a valuation of 64-bit words, so its widening is read off the same state. -/
theorem abiValOf_widen {σ : AbiLayout} {sa : AState} {Γ : Ctxt jasminDialect}
    {V : Ctxt.Valuation Γ} (h : AbiValOf σ sa V) : AbiValOf σ sa (VIR.NarrowWords.mapVal V) := by
  have hΓ := map_wideTy_of_abiValOf V h
  have key : ∀ {Γ' : Ctxt jasminDialect} (_ : Γ' = Γ) (W : Ctxt.Valuation Γ'), W ≍ V →
      AbiValOf σ sa W := by
    intro Γ' e
    subst e
    intro W hW
    obtain rfl := eq_of_heq hW
    exact h
  exact key hΓ _ (VIR.NarrowWords.mapVal_heq_of_wide hΓ V)

/-- **The region back half** on a structured program with one result: the gate
    `regionExportableB` on the program; the narrow-word stages `narrowPrep`, which hold every
    word of a width `8`, `16` or `32` zero extended in a 64-bit register or a 64-bit array
    slot (`widenJ`), remove the masks whose value reaches only width-insensitive operations
    (`maskElim`) and the dead bindings (`NFProg.dce`); then the stages `regionBack` on the
    widened program, over the context `Γ.map wideTy`, at the linked functions `linked`.
    `none` when a stage declines or a check refuses. A caller passes a narrow argument in a
    64-bit slot with zero high bits: the valuation it provides is `mapVal V`. -/
def compileRegion (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData := []) :
    Option (Lprog × List (BitVec 8)) :=
  if regionExportableB p = true then
    (VIR.NarrowWords.narrowPrep p).bind fun q => regionBack σ a q linked
  else none

/-- A result of `compileRegion` is a result of `regionBack` on the widened program of a
    program that passes the gate. -/
theorem compileRegion_eq_some {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData}
    {out : Lprog × List (BitVec 8)} :
    compileRegion σ a p linked = some out ↔ regionExportableB p = true ∧
      ∃ q, VIR.NarrowWords.narrowPrep p = some q ∧ regionBack σ a q linked = some out := by
  unfold compileRegion
  by_cases h : regionExportableB p = true
  · simp only [h, ite_true, true_and, Option.bind_eq_some_iff]
  · simp only [h, Bool.false_eq_true, ite_false, reduceCtorEq, false_and]

/-- **On a program without `call` the back half does not read the linked functions.** -/
theorem compileRegion_of_callFree (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} (h : p.callFree = true)
    (linked : List CalleeData) : compileRegion σ a p linked = compileRegion σ a p := by
  unfold compileRegion
  split
  · cases hq : VIR.NarrowWords.narrowPrep p with
    | none => rfl
    | some q =>
        simp only [Option.bind_some]
        exact regionBack_of_callFree σ a ((VIR.NarrowWords.callFree_narrowPrep hq).trans h)
          linked
  · rfl

/-- **The specification of the back half**: every result of `compileRegion` on `p` comes from
    a program that passes `regionExportableB`, whose narrow-word stages return a program `q`
    over `Γ.map wideTy` on which the stages of `regionBack` run as `regionBack_spec` states:
    `q` passes `regionExportableB`, with an export `r0`, the export `r` the gate checks, a
    printed body whose gated encoder's bytes are the result's bytes, and an allocation
    certificate `cert`, `r` passing `regionCoB` and the body passing `regionCtB` at `cert`,
    and the webs passing the side conditions `regionFrameOkB` of the frame renaming. -/
theorem compileRegion_spec {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : compileRegion σ a p = some (P, bytes)) :
    regionExportableB p = true ∧ ∃ q, VIR.NarrowWords.narrowPrep p = some q
      ∧ regionExportableB (legalizeRegion q) = true ∧ ∃ r0 r b cert,
        exportR Γ.length a.fname (legalizeRegion q) Γ.length 0 = some r0
        ∧ r = regionGateExp a none (VIR.NarrowWords.wideTy t)
            (regionWebsAt (regionWebsEx σ exportReg) none r0)
        ∧ X86Backend.LprogBytes.encodeLfundefBytesChecked b = some bytes
        ∧ regionCoB σ exportReg b (VIR.NarrowWords.wideTy t) r.code r.res cert = true
        ∧ regionCtB σ exportReg b (VIR.NarrowWords.wideTy t) r.code r.res cert = true
        ∧ regionFrameOkB σ a none (VIR.NarrowWords.wideTy t)
            (regionWebsAt (regionWebsEx σ exportReg) none r0) = true
        ∧ ∃ P0, regionLprogC a (legalizeRegion q) none (regionWebsEx σ exportReg)
          = some (P0, cert) := by
  obtain ⟨hB, q, hq, hb⟩ := compileRegion_eq_some.mp h
  have hs := regionBack_spec hb
  rw [List.length_map] at hs
  exact ⟨hB, q, hq, hs⟩

/-- **Correctness of the back half, with the callee-saved registers.** For a result
    `(P, bytes)` of `compileRegion σ a p`: from
    every entry state `sa` satisfying `σ.Regions` at which `σ` reads the widened valuation
    `mapVal V` (each narrow argument in a 64-bit slot with zero high bits), at every `V` at
    which `p` denotes `v` at some fuel, the bytes decode to a program that halts on the
    machine from `sa` in a state `sa'` from which `σ` reads back the widened result. The stack
    register of `sa'` holds its value in `sa`, so does every callee-saved register of
    System V (`DecodedCT.calleeSaved`: `%rbx`, `%rbp`, `%r12` to `%r15`), and the memory of
    `sa'` agrees with that of `sa` at every byte outside the stack words `%rsp + o`,
    `frameLo ≤ o ≤ frameHi`, and outside
    the words of each pointer region of `σ`, at the registers of `sa`. The last conjunct, a run
    of the address machine at some body and fuel,
    does not relate that body to the bytes and states nothing of their accesses. -/
theorem compileRegion_correct_saved {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : compileRegion σ a p = some (P, bytes))
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa (VIR.NarrowWords.mapVal V))
    (hreg : σ.Regions sa) (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal (VIR.NarrowWords.wideTy t) (VIR.NarrowWords.transTy
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ body frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  obtain ⟨-, q, hq, hb⟩ := compileRegion_eq_some.mp h
  have hw := VIR.NarrowWords.narrowPrep_denote hq hv
  cases v with
  | cons x xs =>
      cases xs
      exact regionBack_correct hb sa (VIR.NarrowWords.mapVal V) hV hreg fuel hw

/-- **Correctness of the back half.** For a result `(P, bytes)` of `compileRegion σ a p`: from
    every entry state `sa` satisfying `σ.Regions` at which `σ` reads the widened valuation
    `mapVal V` (each narrow argument in a 64-bit slot with zero high bits), at every `V` at
    which `p` denotes `v` at some fuel, the bytes decode to a program that halts on the
    machine from `sa` in a state `sa'` from which `σ` reads back the widened result. The stack
    register of `sa'` holds its value in `sa`, and the memory of `sa'` agrees with that of
    `sa` at every byte outside the stack words `%rsp + o`, `frameLo ≤ o ≤ frameHi`, and outside
    the words of each pointer region of `σ`, at the registers of `sa`. The last conjunct, a run
    of the address machine at some body and fuel,
    does not relate that body to the bytes and states nothing of their accesses. -/
theorem compileRegion_correct {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : compileRegion σ a p = some (P, bytes))
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa (VIR.NarrowWords.mapVal V))
    (hreg : σ.Regions sa) (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal (VIR.NarrowWords.wideTy t) (VIR.NarrowWords.transTy
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ body frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  obtain ⟨prog, sa', hd, hh, hR, hsp, -, hkeep, hA⟩ :=
    compileRegion_correct_saved h sa V hV hreg fuel hv
  exact ⟨prog, sa', hd, hh, hR, hsp, hkeep, hA⟩

/-- **Correctness of the back half on 64-bit arguments**, the statement of `regionBack_correct`
    for `compileRegion`: at a valuation `V` that `σ` reads off `sa` (whose context then holds
    64-bit words only, `abiValOf_widen`) and a result type other than an array of narrow
    words (`denVal_wideTy_transTy`), `σ` reads back the source value of the result. -/
theorem compileRegion_correct_wide {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : compileRegion σ a p = some (P, bytes))
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) (hn : narrowArrB t = false := by decide) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ body frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  rw [← denVal_wideTy_transTy hn]
  exact compileRegion_correct h sa V (abiValOf_widen hV) hreg fuel hv

/-- **Correctness of the back half on 64-bit arguments, with the callee-saved registers**,
    the statement of `regionBack_correct` for `compileRegion`: at a valuation `V` that `σ`
    reads off `sa` (whose context then holds 64-bit words only, `abiValOf_widen`) and a
    result type other than an array of narrow words (`denVal_wideTy_transTy`), `σ` reads
    back the source value of the result. -/
theorem compileRegion_correct_wide_saved {σ : AbiLayout} {a : AbiNames}
    {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : compileRegion σ a p = some (P, bytes))
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) (hn : narrowArrB t = false := by decide) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ body frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  rw [← denVal_wideTy_transTy hn]
  exact compileRegion_correct_saved h sa V (abiValOf_widen hV) hreg fuel hv

/-- **Over a context and result type of 64-bit words, the back half runs on a program that
    denotes as the source.** When `wideTy` fixes the context and the result type of `p`, a
    result of `compileRegion` on `p` is a result of `regionBack` on the widened program carried
    back to them, `castProg hΓ ht q`, which denotes what `p` denotes
    (`NarrowWords.narrowPrep_cast_denote`), is constant time where `p` is
    (`NarrowWords.narrowPrep_cast_nfct`) and has the calls of `p`
    (`NarrowWords.narrowPrep_cast_callFree`). -/
theorem compileRegion_wide {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData}
    {out : Lprog × List (BitVec 8)} (hΓ : Γ.map VIR.NarrowWords.wideTy = Γ)
    (ht : [t].map VIR.NarrowWords.wideTy = [t]) (h : compileRegion σ a p linked = some out) :
    regionExportableB p = true ∧ ∃ q, VIR.NarrowWords.narrowPrep p = some q
      ∧ regionBack σ a (VIR.NarrowWords.castProg hΓ ht q) linked = some out := by
  obtain ⟨hB, q, hq, hb⟩ := compileRegion_eq_some.mp h
  refine ⟨hB, q, hq, ?_⟩
  have key : ∀ {Γ' : Ctxt jasminDialect} {t' : JasminTy} (e₁ : Γ' = Γ) (e₂ : [t'] = [t])
      (r : NFProg jasminDialect Γ' [t']),
      regionBack σ a (VIR.NarrowWords.castProg e₁ e₂ r) linked = regionBack σ a r linked := by
    intro Γ' t' e₁ e₂ r
    subst e₁
    obtain rfl : t' = t := (List.cons.inj e₂).1
    rfl
  rw [key hΓ ht q]
  exact hb

/-- **Over a context of 64-bit words, the back half runs on a program that denotes the widened
    source.** When `wideTy` fixes the context of `p`, a result of `compileRegion` on `p` is a
    result of `regionBack` on the widened program carried back to the context of `p`,
    `castProg hΓ rfl q`, which has the calls of `p` and denotes, at every call environment, the
    widened denotation of `p` (`NarrowWords.narrowPrep_castCtx_denoteAt`). -/
theorem compileRegion_ctx {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData}
    {out : Lprog × List (BitVec 8)} (hΓ : Γ.map VIR.NarrowWords.wideTy = Γ)
    (h : compileRegion σ a p linked = some out) :
    regionExportableB p = true ∧ ∃ q, VIR.NarrowWords.narrowPrep p = some q
      ∧ regionBack σ a (VIR.NarrowWords.castProg hΓ rfl q) linked = some out
      ∧ (VIR.NarrowWords.castProg hΓ rfl q).callFree = p.callFree
      ∧ ∀ (E : CallEnv jasminDialect) (fuel : Nat) (V : Ctxt.Valuation Γ),
        (VIR.NarrowWords.castProg hΓ rfl q).denoteAt E fuel V = (p.denoteAt E fuel V).map
          (BlockLoweringExtend.transArgs VIR.NarrowWords.wideTy
            (fun x => VIR.NarrowWords.transTy x)) := by
  obtain ⟨hB, q, hq, hb⟩ := compileRegion_eq_some.mp h
  have key : ∀ {Γ' : Ctxt jasminDialect} {t' : JasminTy} (e₁ : Γ' = Γ)
      (r : NFProg jasminDialect Γ' [t']),
      regionBack σ a (VIR.NarrowWords.castProg e₁ rfl r) linked = regionBack σ a r linked ∧
        (VIR.NarrowWords.castProg e₁ rfl r).callFree = r.callFree := by
    intro Γ' t' e₁ r
    subst e₁
    exact ⟨rfl, rfl⟩
  refine ⟨hB, q, hq, (key hΓ q).1.trans hb,
    (key hΓ q).2.trans (VIR.NarrowWords.callFree_narrowPrep hq), fun E fuel V =>
    VIR.NarrowWords.narrowPrep_castCtx_denoteAt E hΓ hB hq fuel V⟩

end CatCrypt.Crypto.SecureCompilation.Haxc
