/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionKernel
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkedKernel
public import CatCrypt.Crypto.SecureCompilation.Haxc.Decompile
public import CatCrypt.Crypto.SecureCompilation.Haxc.ComposeV1

/-!
# A compiled call-free module as a linked kernel

A program `p` that `compileRegion` compiles to the bytes `bytes`, packaged as the linked
function `LinkedFn.ofRegion` at those bytes, is a linked kernel (`LinkedKernel`) of another
module. The code obligation of `LinkedKernel` is `ofRegion_meets_of_calleeSpec` at the
specification `calleeSpec_of_compileRegion` of the compiled code; the shape is one of the two
kernel shapes, read off the layout; the remaining fields are the facts of the record that the
compiled code does not fix (the kinds of the meaning, the arity, distinct argument registers,
the frame bound and the precondition at the call sites), stated as hypotheses.

## Main results

* `kernelShape_ofRegion_ins`, `kernelShape_ofRegion_out`: the two kernel shapes of
  `LinkedFn.ofRegion` from its layout.
* `linkedKernel_ofRegion_of_compile`: `LinkedFn.ofRegion` at the bytes of `compileRegion` is a
  linked kernel.
* `compileRegion_of_compileA`: on a module without linked functions or pair tail,
  `compileA` is `compileRegion` on a call-free program of the region front.
* `linkedKernel_of_compileA`: the module compiled by `compileA` is a linked kernel.
* `ins_ofRegion`: the parameters of the data of `LinkedFn.ofRegion` read off its layout.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionKernelCompiled

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionKernel
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel KernelShape)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (phys gpOk)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState InRange8)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (Loc abiRegs resLocs)
open CatCrypt.Crypto.SecureCompilation.VIR.ComLevelCheck (Labels)
open CatCrypt.Crypto.SecureCompilation.Dialects.NFLeak (NFCT)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)
open CatCrypt.Crypto.Hax (LinkedFn)

section OfRegion

variable {name : String} {params : List (String × NFDialect.NfTy)} {res : NFDialect.NfTy}
  {sem : List _root_.Hax.Value → Option _root_.Hax.Value}
  {sem_res : ∀ vals v, sem vals = some v →
    (CatCrypt.Crypto.Hax.ImpToNF.dec res v).isSome = true}
  {σ : AbiLayout} {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
  {clob : List String} {F : Nat} {bytes : List (BitVec 8)}
  {hsem : ∀ sa sa' v, regionPre σ p sa → regionPost σ p sa sa' →
    sem (σ.args.map (·.read sa)) = some v → σ.ResultOf sa sa' v} {h0 : σ.pubWords = []}
  {K : StorePol}

/-- The parameters of the data of `LinkedFn.ofRegion` are the parameters `ins` when the
    argument registers of `σ`, in the upper-case names of the region back half, each with
    the kind `CalleeData.ins` reads off the array positions of `σ`, are `ins`. -/
theorem ins_ofRegion {ins : List (String × ArgKind)}
    (hins : (σ.args.map fun a => ((a.reg.drop 1).toString).toUpper).mapIdx (fun i a =>
      (a, match CatCrypt.Crypto.Hax.insArrArgs (σ.args.map (·.kind)) i with
        | some m => ArgKind.words m
        | none => ArgKind.scalar)) = ins)
    {c : CalleeData} (hc : (LinkedFn.ofRegion name params res sem sem_res σ p clob F bytes
      hsem h0 K).calleeData = some c) : c.ins = ins := by
  obtain ⟨-, -, hargs, -, -, -, -, -, -, -, -, harr⟩ := LinkedFn.calleeData_eq hc
  unfold CalleeData.ins
  rw [hargs, harr]
  exact hins

/-- **The word-result shape of `LinkedFn.ofRegion`.** If the parameters of `σ` are, in order,
    the parameters `ins` (as `CalleeData.ins` reads them off `σ`, `hins`) in the registers of
    their general-purpose names, the result of `σ` is the register of the general-purpose
    name `r` (in the upper-case names of the region back half, `hr`), `clob` holds that
    register, the result type has no array length and the footprint of `K` lies in the
    `F + K.red` bytes below the entry stack register, then the data of `LinkedFn.ofRegion` has
    the shape `KernelShape.ins`. -/
theorem kernelShape_ofRegion_ins {ins : List (String × ArgKind)} {r : String}
    (hins : (σ.args.map fun a => ((a.reg.drop 1).toString).toUpper).mapIdx (fun i a =>
      (a, match CatCrypt.Crypto.Hax.insArrArgs (σ.args.map (·.kind)) i with
        | some m => ArgKind.words m
        | none => ArgKind.scalar)) = ins)
    (hargs : σ.args.map (fun a => (a.reg, a.kind)) = ins.map fun q => (phys q.1, q.2))
    (hres : σ.result = .reg (phys r)) (hr : (((phys r).drop 1).toString).toUpper = r)
    (hgp : ∀ q ∈ ins, gpOk q.1 = true) (hrgp : gpOk r = true)
    (hclob : clob.contains (phys r) = true) (hlen : arrLen? res = none)
    (hK : ∀ (s : AState) x, KeepFoot K F s.regs x → InFrame (s.regs "%rsp") (F + K.red) x
      := by exact fun _ _ hx => keepFoot_frame.1 hx)
    {c : CalleeData} (hc : (LinkedFn.ofRegion name params res sem sem_res σ p clob F bytes
      hsem h0 K).calleeData = some c) :
    KernelShape (LinkedFn.ofRegion name params res sem sem_res σ p clob F bytes hsem h0 K) c := by
  have hcr : c.res = .reg r := by
    have h1 := (LinkedFn.calleeData_eq hc).1
    simp only [LinkedFn.calleeRes, LinkedFn.ofRegion, hres, hr, Option.some.injEq] at h1
    exact h1.symm
  have hrr : c.resReg = r := by
    simp [CalleeData.resReg, hcr]
  refine .ins ?_ hlen
  rw [ins_ofRegion hins hc, hrr]
  exact ⟨hargs, hres, hgp, hrgp, hclob,
    fun s x hx => inFrame_of_le (le_max_left _ _) (hK s x hx)⟩

/-- **The out shape of `LinkedFn.ofRegion`.** If the parameters of `σ` are, in order, the
    parameters `ins` (as `CalleeData.ins` reads them off `σ`, `hins`) in the registers of
    their general-purpose names, one of them the destination, an array of `n` words at the
    register of `po`, the result of `σ` is the `n` words at that register, the result type
    has the array length `n`, and the footprint of `K` lies in the `F + K.red` bytes below the
    entry stack register and those `n` words, then the data of `LinkedFn.ofRegion` has the
    shape `KernelShape.out` (`outLayout_ofRegion`). -/
theorem kernelShape_ofRegion_out {ins : List (String × ArgKind)} {po : String} {n : Nat}
    (hins : (σ.args.map fun a => ((a.reg.drop 1).toString).toUpper).mapIdx (fun i a =>
      (a, match CatCrypt.Crypto.Hax.insArrArgs (σ.args.map (·.kind)) i with
        | some m => ArgKind.words m
        | none => ArgKind.scalar)) = ins)
    (hargs : σ.args.map (fun a => (a.reg, a.kind)) = ins.map fun q => (phys q.1, q.2))
    (hdest : (po, ArgKind.words n) ∈ ins) (hres : σ.result = .words (phys po) n)
    (hgp : ∀ q ∈ ins, gpOk q.1 = true) (hlen : arrLen? res = some n)
    (hK : ∀ (s : AState) x, KeepFoot K F s.regs x →
      InFrame (s.regs "%rsp") (F + K.red) x ∨
        ∃ j < n, Ascent.AddrMem.InRange8 (X86Backend.ImageAddrSim.cellAt (s.regs (phys po)) j) x
      := by exact fun _ _ hx => Or.inl (keepFoot_frame.1 hx))
    {c : CalleeData} (hc : (LinkedFn.ofRegion name params res sem sem_res σ p clob F bytes
      hsem h0 K).calleeData = some c) :
    KernelShape (LinkedFn.ofRegion name params res sem sem_res σ p clob F bytes hsem h0 K) c := by
  refine .out po n ?_ hlen
  rw [ins_ofRegion hins hc]
  exact outLayout_ofRegion hargs hdest hres hgp hK

/-- **A region-compiled linked function is a linked kernel.** Let `compileRegion σ a p` give the
    bytes of `l = LinkedFn.ofRegion …` over a context that `wideTy` fixes, at a result type
    that is not an array of narrow words, decoding to the block `q` that passes `keepCheckWB` at
    the clobbered registers, the frame size and the store policy `K` of the record, on a
    program `p` constant time at the source events for labels `L` that agree with the public
    data of `σ`. Let the read-back of the result of `σ` read at entry only registers of
    `abiRegs σ`, and the footprint of `K` satisfy `hK` of `ofRegion_meets_of_calleeSpec`. Then
    `l` is a linked kernel when it has a result that is no slice, a meaning defined only on
    arguments of its parameter kinds, the parameter kinds and the arity of its layout,
    distinct argument registers, a frame that with the return word fits below `2 ^ 64`, its
    precondition at its call sites, and a kernel shape at its data. -/
theorem linkedKernel_ofRegion_of_compile {a : AbiNames} {P : Lprog}
    (hΓ : Γ.map VIR.NarrowWords.wideTy = Γ) (ht : narrowArrB t = false)
    (h : compileRegion σ a p = some (P, bytes)) {q : List RInstr}
    (hq : decodeLprog bytes = some q)
    (hk : keepCheckWB q (fun x => clob.contains x) F K = true) (L : Labels Γ)
    (hsrc : ∀ fuel, NFCT (jLeakModel JLeakParams.owned) L fuel p) (hL : PubLabelsOK σ L)
    (hsub : ∀ r ∈ resultRegs σ.result, r ∈ abiRegs σ) {l : LinkedFn}
    (hl : l = LinkedFn.ofRegion name params res sem sem_res σ p clob F bytes hsem h0 K)
    (hslice : ∀ t, l.res ≠ .slice t)
    (hsk : ∀ vals v, l.sem vals = some v → vals.map valKind = linkedKinds l)
    (hkinds : linkedKinds l = l.layout.args.map (·.kind))
    (harity : l.params.length = l.layout.args.length)
    (hnd : (l.layout.args.map (·.reg)).Nodup) (hfit : l.frame + 8 ≤ 2 ^ 64)
    (hcall : l.CallSitePre fun vals => (l.sem vals).isSome = true)
    (hshape : ∀ c, l.calleeData = some c → KernelShape l c)
    (hK : ∀ a s x, (l.contractPre a).holds s → KeepFoot K F s.regs x →
        InFrame (s.regs "%rsp") (F + K.red) x ∨
          (Loc.mem x ∈ resLocs (entryRegs a.rv) σ.result ∧ ¬ InRange8 a.sp x)
      := by exact fun _ _ _ _ hx => Or.inl (keepFoot_frame.1 hx)) :
    LinkedKernel l := by
  have hmeets : l.Meets := by
    subst hl
    exact ofRegion_meets_of_calleeSpec hq
      (calleeSpec_of_compileRegion (args := []) (res := none) hΓ ht h hq hk L hsrc hL)
      (read_entryRegs_of_sub hsub)
      (fun _ _ hs => LinkedFnMeets.pre_of_callSite hcall hs) hK
  exact ⟨hslice, hsk, fun _ _ => hkinds, harity, hnd, hfit, hcall,
    fun c hc => ⟨hshape c hc, hmeets⟩⟩

end OfRegion

section OfCompileA

/-- **The compiler `compileA` on a module without linked functions, pair tail or narrow
    words is `compileRegion` on a call-free program of the region front.** -/
theorem compileRegion_of_compileA {m : CatCrypt.Crypto.Hax.HaxModule} {σ : AbiLayout}
    {fname : String} {P : Lprog} {bytes : List (BitVec 8)} (hlinked : m.linked = [])
    (hp : pairTailOf m σ = none) (hn : narrowOk m σ = false)
    (hc : compileA m σ fname = some (P, bytes)) :
    ∃ (t : JasminTy) (q : NFProg jasminDialect (nfCtx σ) [t]),
      haxEntry.frontR σ m = some ⟨nfCtx σ, t, .regions q⟩ ∧
        compileRegion σ (haxEntry.names fname σ) q = some (P, bytes) ∧ q.callFree = true := by
  rw [linkedNil_compileA_eq hlinked σ fname hp hn] at hc
  obtain ⟨t, q, hf, hcr⟩ := NFEntry.compileR_spec hc
  exact ⟨t, q, hf, hcr, callFree_of_compileRegion hcr⟩

/-- **A module compiled by `compileA` is a linked kernel.** For a module without linked
    functions, pair tail or narrow words whose region front is the structured program `p`
    and whose result is `(P, bytes)`, `LinkedFn.ofRegion` at `p` and `bytes` is a linked
    kernel (`linkedKernel_ofRegion_of_compile`) when the facts of the record that the bytes
    do not fix hold. -/
theorem linkedKernel_of_compileA {m : CatCrypt.Crypto.Hax.HaxModule} {σ : AbiLayout}
    {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hlinked : m.linked = []) (hp : pairTailOf m σ = none)
    (hn : narrowOk m σ = false) (hc : compileA m σ fname = some (P, bytes))
    {name : String} {params : List (String × NFDialect.NfTy)} {res : NFDialect.NfTy}
    {sem : List _root_.Hax.Value → Option _root_.Hax.Value}
    {sem_res : ∀ vals v, sem vals = some v →
      (CatCrypt.Crypto.Hax.ImpToNF.dec res v).isSome = true}
    {t : JasminTy} {q : NFProg jasminDialect (nfCtx σ) [t]}
    (hf : haxEntry.frontR σ m = some ⟨nfCtx σ, t, .regions q⟩)
    {clob : List String} {F : Nat}
    {hsem : ∀ sa sa' v, regionPre σ q sa → regionPost σ q sa sa' →
      sem (σ.args.map (·.read sa)) = some v → σ.ResultOf sa sa' v} {h0 : σ.pubWords = []}
    {K : StorePol} (ht : narrowArrB t = false) {q' : List RInstr}
    (hq : decodeLprog bytes = some q')
    (hk : keepCheckWB q' (fun x => clob.contains x) F K = true) (L : Labels (nfCtx σ))
    (hsrc : ∀ fuel, NFCT (jLeakModel JLeakParams.owned) L fuel q) (hL : PubLabelsOK σ L)
    (hsub : ∀ r ∈ resultRegs σ.result, r ∈ abiRegs σ) {l : LinkedFn}
    (hl : l = LinkedFn.ofRegion name params res sem sem_res σ q clob F bytes hsem h0 K)
    (hslice : ∀ t, l.res ≠ .slice t)
    (hsk : ∀ vals v, l.sem vals = some v → vals.map valKind = linkedKinds l)
    (hkinds : linkedKinds l = l.layout.args.map (·.kind))
    (harity : l.params.length = l.layout.args.length)
    (hnd : (l.layout.args.map (·.reg)).Nodup) (hfit : l.frame + 8 ≤ 2 ^ 64)
    (hcall : l.CallSitePre fun vals => (l.sem vals).isSome = true)
    (hshape : ∀ c, l.calleeData = some c → KernelShape l c)
    (hK : ∀ a s x, (l.contractPre a).holds s → KeepFoot K F s.regs x →
        InFrame (s.regs "%rsp") (F + K.red) x ∨
          (Loc.mem x ∈ resLocs (entryRegs a.rv) σ.result ∧ ¬ InRange8 a.sp x)
      := by exact fun _ _ _ _ hx => Or.inl (keepFoot_frame.1 hx)) :
    LinkedKernel l := by
  obtain ⟨t', q', hf', hcr, -⟩ := compileRegion_of_compileA hlinked hp hn hc
  rw [hf, Option.some.injEq] at hf'
  cases hf'
  exact linkedKernel_ofRegion_of_compile (nfCtx_wide σ) ht hcr hq hk L hsrc hL hsub hl hslice
    hsk hkinds harity hnd hfit hcall hshape hK

end OfCompileA

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionKernelCompiled
