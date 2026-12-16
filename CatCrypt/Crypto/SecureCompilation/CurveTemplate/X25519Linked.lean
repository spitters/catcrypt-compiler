/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519LinkedData
public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519LinkedData
public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519BytesSpec
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernelAbi

/-!
# The X25519 byte kernel as a linked function

The X25519 byte kernel `x25519KProg` (module `X25519LinkedData`), compiled by the region back
half `compileRegion` under the layout `redLayout x25519KAbi x25519KFrame`: the secret-key
bytes `sk` as 32 words at `%rdi`, the u-coordinate bytes `pk` as 32 words at `%rsi`, each word
holding one byte, and the result the 32 words at `%rdi`. It is the template kernel
`x25519KData`, whose linked function `x25519Kernel` has the meaning the reference function
`Spec.x25519_spec` on arguments whose words lie below `256`.

The results downstream of the compile take the hypothesis `x25519KCICheck = true`: the
footprint, read-only and clobber checks of `frameCheck` and the level check of the program.
The emitter executable `linked-kernel-emit` (row `x25519`) evaluates the same check and writes
the object only when it holds.

## Main definitions

* `x25519KRef`: the reference function on source values.
* `x25519KVal`: the valuation of the layout at an entry state.
* `x25519KCICheck`: the frame check, the level check and the frame bound of the kernel.
* `x25519KFrame`: the frame size of the code at the layout `x25519KAbi`.
* `x25519KData`: the data of the template kernel at a frame size.
* `x25519Kernel`: the linked function of the compiled kernel.
* `x25519KernelAbi`: the same code at the System V convention, without the callee-saved
  registers in its clobber set.

## Main results

* `x25519KProg_spec`: the program computes `Spec.x25519_spec` on byte arrays.
* `x25519K_ref_value`: the program has the value of the reference function at the valuation
  of the layout.
* `x25519K_check`: the kernel passes its check where `x25519KCICheck` holds.
* `x25519Kernel_meets`, `x25519Kernel_linked`: the code of the kernel meets the contract of
  its record, and the kernel is a linked kernel.
* `x25519KernelAbi_clob`, `x25519KernelAbi_meets`, `x25519KernelAbi_linked`: the clobber set of
  `x25519KernelAbi` has no callee-saved register, its code meets the contract, and it is a
  linked kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.HashTemplate
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf wordsFn)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.Hax (LinkedFn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (isResRegion)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (abiRegs)
open CatCrypt.Crypto.SecureCompilation.Dialects.NFLeak (NFCT allSecret)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbsSolinas
  (lowerOpL encL encL_fp GoodL blockSquareL)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.SolinasInstances (curve25519)
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519BytesSpec (bytesArr)
open CatCrypt.Crypto.KeyAgreement.X25519
open CatCrypt.Crypto.ECC
open _root_.Hax (Value)

/-! ## 1. The meaning -/

/-- The 32 bytes of 32 words: the low byte of each word. -/
def wordsBytes (W : Fin 32 → BitVec 64) : Spec.X25519Word :=
  Vector.ofFn fun i => (W i).toNat.toUInt8

/-- The words of the bytes of 32 words below `256` are those words. -/
theorem bytesArr_wordsBytes (W : Fin 32 → BitVec 64) (h : ∀ i, (W i).toNat < 256) :
    bytesArr (wordsBytes W) = W := by
  funext i
  have hi := h i
  simp [bytesArr, wordsBytes]
  grind

/-- **The reference function on source values** of the parameters `sk` and `pk`: both arrays
    decoded as arrays of 32 words; where every word lies below `256`, the words of
    `Spec.x25519_spec` at the bytes of the secret key and of the u-coordinate. -/
noncomputable def x25519KRef (vals : List Value) : Option (Fin 32 → BitVec 64) :=
  match vals with
  | [sv, pv] =>
      (dec (.arr 32 (.word 64)) sv).bind fun S =>
      (dec (.arr 32 (.word 64)) pv).bind fun P =>
        if (∀ i, (S i).toNat < 256) ∧ (∀ i, (P i).toNat < 256) then
          some (bytesArr (Spec.x25519_spec (wordsBytes S) (wordsBytes P)))
        else none
  | _ => none

/-- The reference function returns values only on arguments of the kinds of the layout. -/
theorem x25519K_ref_kinds : ∀ vals r, x25519KRef vals = some r →
    vals.map valKind = x25519KAbi.args.map (·.kind) := by
  intro vals r h
  rcases vals with _ | ⟨sv, _ | ⟨pv, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [x25519KRef, reduceCtorEq] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, h1, _, h2, -⟩ := h
  simp only [List.map_cons, List.map_nil, valKind_of_dec_arr h1, valKind_of_dec_arr h2]
  rfl

/-- **The program computes X25519 on byte arrays**: at the words of the u-coordinate bytes
    (the head of the context) and of the secret-key bytes, the program returns the words of
    `Spec.x25519_spec`. -/
theorem x25519KProg_spec (fuel : Nat) (sk pk : Spec.X25519Word) :
    x25519KProg.denote fuel (.cons (bytesArr pk) (.cons (bytesArr sk) .nil))
      = some (.cons (bytesArr (Spec.x25519_spec sk pk)) .nil) :=
  X25519BytesSpec.x25519BytesBody_spec (lowerOpL curve25519) (fun x => encL curve25519 x)
    (GoodL curve25519) (blockSquareL curve25519)
    (fun _ _ => Or.inl rfl)
    (fun _ _ => Or.inr (Or.inl rfl))
    (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
    (fun x => encL_fp curve25519 x) fuel sk pk

/-- The program at two arrays of 32 words below `256` returns the words of `Spec.x25519_spec`
    at their bytes. -/
theorem x25519KProg_words (fuel : Nat) (S P : Fin 32 → BitVec 64)
    (hS : ∀ i, (S i).toNat < 256) (hP : ∀ i, (P i).toNat < 256) :
    x25519KProg.denote fuel (.cons P (.cons S .nil))
      = some (.cons (bytesArr (Spec.x25519_spec (wordsBytes S) (wordsBytes P))) .nil) := by
  have h := x25519KProg_spec fuel (wordsBytes S) (wordsBytes P)
  rwa [bytesArr_wordsBytes S hS, bytesArr_wordsBytes P hP] at h

/-! ## 2. The valuation of the layout -/

/-- The valuation of the entry state `sa`: the 32 u-coordinate words at `%rsi` and the 32
    secret-key words at `%rdi`, in the reverse order of the parameters. -/
def x25519KVal (sa : AState) : Ctxt.Valuation X25519Bytes.inCtx :=
  .cons (wordsFn sa (sa.regs "%rsi") 32) (.cons (wordsFn sa (sa.regs "%rdi") 32) .nil)

/-- The layout `x25519KAbi` reads the valuation `x25519KVal sa` off the entry state `sa`. -/
theorem abiValOf_x25519K (sa : AState) : AbiValOf x25519KAbi sa (x25519KVal sa) where
  arg := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl
  reg := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩
  arr := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩ <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **The reference function at the layout reading**: where the reference function returns
    `r` at the source values the layout reads off the entry state `sa`, the program has the
    value `r` at the valuation `x25519KVal sa`, at every fuel. -/
theorem x25519K_ref_value (sa : AState) (r : Fin 32 → BitVec 64)
    (h : x25519KRef (x25519KAbi.args.map (·.read sa)) = some r) (fuel : Nat) :
    x25519KProg.denote fuel (x25519KVal sa) = some (.cons r .nil) := by
  have hvals : x25519KAbi.args.map (·.read sa) = [.array (wordsAt sa.mem (sa.regs "%rdi") 32),
      .array (wordsAt sa.mem (sa.regs "%rsi") 32)] := by
    rfl
  rw [hvals] at h
  dsimp only [x25519KRef] at h
  rw [X86Backend.LinkedFnCallee.dec_arr_wordsAt, X86Backend.LinkedFnCallee.dec_arr_wordsAt,
    Option.bind_some, Option.bind_some] at h
  split at h
  · obtain ⟨hS, hP⟩ := ‹_ ∧ _›
    obtain rfl := (Option.some.inj h).symm
    exact x25519KProg_words fuel _ _ hS hP
  · simp at h

/-! ## 3. The checks -/

/-- The level check of the program at the all-secret labels of its context. -/
def x25519KLevel : Bool :=
  (Dialects.NFLeak.NFProg.levelCheck (jLeakModel JLeakParams.owned) x25519KProg
    (allSecret X25519Bytes.inCtx)).isSome

/-- **The check of the X25519 byte kernel at the frame of its code**: `frameCheck` of the
    program under `x25519KAbi` with the store policy `x25519KPol` and the clobber set
    `x25519KClob`, the level check `x25519KLevel`, and the bound `2 ^ 32` on the frame size of
    the code, which leaves room for the argument arrays beside the frame. -/
def x25519KCICheck : Bool :=
  frameCheck x25519KAbi (nfAbiNames "x25519" x25519KAbi) x25519KProg x25519KPol x25519KClob
    && x25519KLevel
    && decide (codeFrame x25519KAbi (nfAbiNames "x25519" x25519KAbi) x25519KProg < 2 ^ 32)

/-- The conjuncts of the check of the kernel. -/
theorem x25519KCICheck_and (hck : x25519KCICheck = true) :
    frameCheck x25519KAbi (nfAbiNames "x25519" x25519KAbi) x25519KProg x25519KPol x25519KClob
        = true ∧ x25519KLevel = true ∧
      codeFrame x25519KAbi (nfAbiNames "x25519" x25519KAbi) x25519KProg < 2 ^ 32 := by
  unfold x25519KCICheck at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  exact ⟨hck.1.1, hck.1.2, hck.2⟩

/-- The level check holds where the check of the kernel holds. -/
theorem x25519KLevel_of_check (hck : x25519KCICheck = true) : x25519KLevel = true :=
  (x25519KCICheck_and hck).2.1

/-- The program is constant time at the all-secret labels where its level check holds. -/
theorem x25519K_nfct (hlv : x25519KLevel = true) (fuel : Nat) :
    NFCT (jLeakModel JLeakParams.owned) (allSecret X25519Bytes.inCtx) fuel x25519KProg :=
  Dialects.NFLeak.NFProg.nfCT_of_levelCheck _ fuel _ _ hlv

/-- **The frame size of the code of the X25519 byte kernel**: `codeFrame` of the compiled
    program under `x25519KAbi`. -/
def x25519KFrame : Nat :=
  codeFrame x25519KAbi (nfAbiNames "x25519" x25519KAbi) x25519KProg

/-- The frame of the code fits with its red zone where the check of the kernel holds. -/
theorem x25519KFrame_fit (hck : x25519KCICheck = true) :
    x25519KFrame + redZone + 8 ≤ 2 ^ 64 := by
  rw [x25519KFrame]
  exact fit_of_frameCheck (x25519KCICheck_and hck).1

/-- The frame of the code is below `2 ^ 32` where the check of the kernel holds. -/
theorem x25519KFrame_lt (hck : x25519KCICheck = true) : x25519KFrame < 2 ^ 32 :=
  (x25519KCICheck_and hck).2.2

/-! ## 4. The template kernel -/

/-- **The data of the X25519 byte kernel** at the frame size `F`, under the layout
    `redLayout x25519KAbi F`, where the level check of the program holds. -/
noncomputable def x25519KData (F : Nat) (hF : F + redZone + 8 ≤ 2 ^ 64)
    (hlv : x25519KLevel = true) : ProgKernelData where
  name := "x25519"
  params := [("sk", .arr 32 (.word 64)), ("pk", .arr 32 (.word 64))]
  Γ := X25519Bytes.inCtx
  nOut := 32
  layout := redLayout x25519KAbi F
  clob := x25519KClob
  frame := F
  pol := x25519KPol
  outReg := "%rdi"
  ref := x25519KRef
  val := x25519KVal
  abiValOf_val sa := abiValOf_redLayout (abiValOf_x25519K sa)
  regArr := by decide
  ref_kinds := x25519K_ref_kinds
  kinds_eq := rfl
  arity := rfl
  args_nodup := (by decide : (x25519KAbi.args.map (·.reg)).Nodup)
  pubWords := rfl
  result := rfl
  bounds := rfl
  regions_nodup := (by decide : x25519KAbi.regions.Nodup)
  regions_ro :=
    (by decide : (x25519KAbi.regions.filter fun p => !isResRegion x25519KAbi p).length ≤ 1)
  frameHi := (by decide : x25519KAbi.frameHi ≤ -8)
  out_region := (by decide : ("%rdi", 32) ∈ x25519KAbi.regions)
  out_fit := by norm_num
  wins := by decide
  result_regs := (by decide : ∀ r ∈ resultRegs x25519KAbi.result, r ∈ abiRegs x25519KAbi)
  frame_fit := redLayout_frame_fit hF
  prog := x25519KProg
  ref_read sa r fuel v h hv := by
    rw [x25519K_ref_value sa r h fuel] at hv
    exact (Option.some.inj hv).symm
  denotes sa _ h := by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨0, _, x25519K_ref_value sa r hr 0⟩
  nfct := x25519K_nfct hlv

/-- **The check of the X25519 byte kernel** at the frame of its code, where
    `x25519KCICheck` holds. -/
theorem x25519K_check (hck : x25519KCICheck = true) :
    (x25519KData x25519KFrame (x25519KFrame_fit hck) (x25519KLevel_of_check hck)).check
      = true := by
  refine ProgKernelData.check_of_frameCheck (σ := x25519KAbi) ?_ ?_ ?_
  · dsimp only [x25519KData]
  · dsimp only [x25519KData]
    rw [x25519KFrame]
  · dsimp only [x25519KData]
    exact (x25519KCICheck_and hck).1

set_option linter.style.native false in
/-- The parameters of the layout of the X25519 byte kernel. -/
theorem x25519K_ins : layoutIns x25519KAbi = [("RDI", .words 32), ("RSI", .words 32)] := by
  native_decide

/-- The argument registers of the layout are the physical registers of its parameters. -/
theorem x25519K_args : x25519KAbi.args.map (fun a => (a.reg, a.kind)) =
    [("RDI", ArgKind.words 32), ("RSI", ArgKind.words 32)].map
      fun q => (X86Backend.DecodePrinted.phys q.1, q.2) := by
  decide

/-- **The linked function of the X25519 byte kernel**: the region-compiled program under
    `redLayout x25519KAbi x25519KFrame`, with the meaning the reference function on arguments
    below `256`, the frame size `x25519KFrame` of the code and the store policy
    `x25519KPol`. -/
noncomputable def x25519Kernel (hck : x25519KCICheck = true) : LinkedFn :=
  (x25519KData x25519KFrame (x25519KFrame_fit hck) (x25519KLevel_of_check hck)).kernel
    (x25519K_check hck)

/-- **The code of the X25519 byte kernel meets the contract of its record.** -/
theorem x25519Kernel_meets (hck : x25519KCICheck = true) : (x25519Kernel hck).Meets :=
  ProgKernelData.meets (x25519K_check hck)

/-- **The X25519 byte kernel is a linked kernel** of the out shape, with the destination at
    `%rdi`. -/
theorem x25519Kernel_linked (hck : x25519KCICheck = true) :
    LinkedKernel (x25519Kernel hck) :=
  ProgKernelData.linked (po := "RDI") (x25519K_check hck)
    ((layoutIns_redLayout _ _).trans x25519K_ins)
    ((congrArg (List.map _) (redLayout_args _ _)).trans x25519K_args)
    (by simp [x25519KData]) (by decide) rfl

/-- **The X25519 byte kernel at the System V convention**: the code of `x25519Kernel` at the
    clobber set `abiClob` of the kernel data. -/
noncomputable def x25519KernelAbi (hck : x25519KCICheck = true) : LinkedFn :=
  (x25519KData x25519KFrame (x25519KFrame_fit hck) (x25519KLevel_of_check hck)).abiKernel
    (x25519K_check hck)

/-- No register the X25519 byte kernel may change at the System V convention is
    callee-saved. -/
theorem x25519KernelAbi_clob (hck : x25519KCICheck = true) :
    ∀ x ∈ (x25519KernelAbi hck).clob, x ∉ X86Backend.AsmPrinter.calleeSavedRegs :=
  ProgKernelData.abiKernel_clob (x25519K_check hck)

/-- **The code of the X25519 byte kernel meets the contract at the System V convention.** -/
theorem x25519KernelAbi_meets (hck : x25519KCICheck = true) : (x25519KernelAbi hck).Meets :=
  ProgKernelData.meets_abi (x25519K_check hck)

/-- **The X25519 byte kernel at the System V convention is a linked kernel** of the out shape,
    with the destination at `%rdi`. -/
theorem x25519KernelAbi_linked (hck : x25519KCICheck = true) :
    LinkedKernel (x25519KernelAbi hck) :=
  ProgKernelData.linked_abi (po := "RDI") (x25519K_check hck)
    ((layoutIns_redLayout _ _).trans x25519K_ins)
    ((congrArg (List.map _) (redLayout_args _ _)).trans x25519K_args)
    (by simp [x25519KData]) (by decide) rfl

end CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked
