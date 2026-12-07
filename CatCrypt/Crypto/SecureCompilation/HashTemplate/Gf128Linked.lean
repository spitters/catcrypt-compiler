/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCrypt.Crypto.SecureCompilation.HashTemplate.Gf128
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Gf128
public meta import CatCrypt.Crypto.SecureCompilation.HashTemplate.KeccakLinkedData
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.KeccakLinkedData
public meta import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernel
public meta import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernelAbi
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernelAbi
public meta import CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose

/-!
# The GF(2^128) multiplication as a region-compiled linked function

The GF(2^128) multiplication template `gf128MulBody` over the context of the two arrays of the
layout `gf128KAbi` (the output array `o` of 2 words at `%rdi`, the input array `s` of the four
words `a0 a1 b0 b1` at `%rsi`, the result the 2 words at `%rdi`), compiled by the region back
half `compileRegion`, is the template kernel `gf128KData`, whose linked function `gf128Kernel`
has the meaning the product `Gf2Dialect.mulRed` of the operands `a1 a0` and `b1 b0`, returned as
its low and high words.

The frame size `gf128KFrame` of the code is read off the compiled code under `gf128KAbi`
(`codeFrame`), and the kernel has the layout `redLayout gf128KAbi gf128KFrame`. The check
`gf128KCICheck` (the frame fits and the template check holds at it) is decided by evaluation.

## Main definitions

* `gf128KAbi`, `gf128KFrame`, `gf128KPol`, `gf128KClob`: the layout at which the frame size of
  the code is read, the frame size, the store policy and the clobber set.
* `gf128KRef`: the reference product on source values.
* `gf128KData`: the data of the template kernel at a frame size.
* `gf128Kernel`, `gf128KernelAbi`: the linked function of the compiled template, and its
  System V form.

## Main results

* `gf128KCICheck_true`, `gf128K_check`: the check of `gf128KData` at the frame of its code.
* `gf128Kernel_meets`, `gf128Kernel_linked`: the code of the kernel meets the contract of its
  record, and the kernel is a linked kernel.
* `gf128KernelAbi_meets`, `gf128KernelAbi_linked`: the same at the System V convention.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.Gf128Linked

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.Gf2Dialect (mulRed)
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf wordsFn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (isResRegion)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (abiRegs)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.Hax (LinkedFn)
open CatCrypt.Crypto.SecureCompilation.HashTemplate (gf128MulBody gf128InCtxt gf128Words
  gf128MulBody_value gf128MulBody_events)
open _root_.Hax (Value)

/-! ## 1. The layout -/

/-- **The layout of the GF(2^128) multiplication** at which the frame size of the code is read:
    the output array `o` (2 words) at `%rdi`, the input array `s` (4 words) at `%rsi`, the
    result the 2 words at `%rdi`, and the stack words at the displacements from `-4096` to
    `-8`. The kernel has the layout `redLayout gf128KAbi gf128KFrame`. -/
def gf128KAbi : AbiLayout :=
  AbiLayout.mk [⟨"o", "%rdi", .words 2⟩, ⟨"s", "%rsi", .words 4⟩] [] (.words "%rdi" 2)
    [] (-4096) (-8) [] []

/-- The registers the code of the multiplication may change: every general-purpose register
    other than the stack register. -/
def gf128KClob : List String :=
  ["%rax", "%rbx", "%rcx", "%rdx", "%rsi", "%rdi", "%rbp", "%r8", "%r9", "%r10", "%r11",
    "%r12", "%r13", "%r14", "%r15"]

/-- The store policy of the code of the multiplication: the red zone of `redZone` bytes, and
    the out window of the 16 bytes of the output array at `%rdi`. -/
def gf128KPol : StorePol := ⟨redZone, [("%rdi", 0, 16)]⟩

/-! ## 2. The meaning -/

/-- **The reference product on source values** of the parameters `o` and `s`: the output array
    decoded as an array of 2 words and the input array as an array of 4 words `a0 a1 b0 b1`,
    and the two words of `Gf2Dialect.mulRed (a1 a0) (b1 b0)`. -/
def gf128KRef (vals : List Value) : Option (Fin 2 → BitVec 64) :=
  match vals with
  | [ov, sv] =>
      (dec (.arr 2 (.word 64)) ov).bind fun _ =>
      (dec (.arr 4 (.word 64)) sv).map fun x => gf128Words (mulRed (x 1 ++ x 0) (x 3 ++ x 2))
  | _ => none

/-- The reference product returns values only on arguments of the kinds of the layout. -/
theorem gf128K_ref_kinds : ∀ vals r, gf128KRef vals = some r →
    vals.map valKind = gf128KAbi.args.map (·.kind) := by
  intro vals r h
  unfold gf128KRef at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
    simp only [List.map_cons, List.map_nil, valKind_of_dec_arr hx, valKind_of_dec_arr hy]
    rfl
  · cases h

/-! ## 3. The valuation of the layout -/

/-- The valuation of the multiplication read off the entry state `sa`: the 4 words at `%rsi`
    and the 2 words at `%rdi`. -/
def gf128KVal (sa : AState) : Ctxt.Valuation gf128InCtxt :=
  .cons (wordsFn sa (sa.regs "%rsi") 4) (.cons (wordsFn sa (sa.regs "%rdi") 2) .nil)

/-- The layout reads `gf128KVal sa` off the entry state `sa`. -/
theorem abiValOf_gf128K (sa : AState) : AbiValOf gf128KAbi sa (gf128KVal sa) where
  arg := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl
  reg := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩
  arr := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩ <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **The reference product at the layout reading**: at the source values the layout reads off
    the entry state `sa`, the reference product returns the value of the template at
    `gf128KVal sa`. -/
theorem gf128K_ref_read (sa : AState) :
    gf128KRef (gf128KAbi.args.map (·.read sa)) = some (gf128MulBody.denote (gf128KVal sa)) := by
  have hvals : gf128KAbi.args.map (·.read sa) = [.array (wordsAt sa.mem (sa.regs "%rdi") 2),
      .array (wordsAt sa.mem (sa.regs "%rsi") 4)] :=
    rfl
  rw [hvals, gf128KVal, gf128MulBody_value]
  simp only [gf128KRef, X86Backend.LinkedFnCallee.dec_arr_wordsAt, Option.bind_some,
    Option.map_some]
  rfl

/-! ## 4. The template kernel -/

/-- **The data of the GF(2^128) multiplication kernel** at the frame size `F`, under the layout
    `redLayout gf128KAbi F`. -/
def gf128KData (F : Nat) (hF : F + redZone + 8 ≤ 2 ^ 64) : TemplateKernelData where
  name := "gf128_mul"
  params := [("o", .arr 2 (.word 64)), ("s", .arr 4 (.word 64))]
  Γ := gf128InCtxt
  nOut := 2
  body := gf128MulBody
  layout := redLayout gf128KAbi F
  clob := gf128KClob
  frame := F
  pol := gf128KPol
  outReg := "%rdi"
  ref := gf128KRef
  val := gf128KVal
  events := gf128MulBody_events JLeakParams.owned (fun _ => rfl)
  abiValOf_val sa := abiValOf_redLayout (abiValOf_gf128K sa)
  regArr := by decide
  ref_read := gf128K_ref_read
  ref_kinds := gf128K_ref_kinds
  kinds_eq := rfl
  arity := rfl
  args_nodup := (by decide : (gf128KAbi.args.map (·.reg)).Nodup)
  pubWords := rfl
  result := rfl
  bounds := rfl
  regions_nodup := (by decide : gf128KAbi.regions.Nodup)
  regions_ro :=
    (by decide : (gf128KAbi.regions.filter fun p => !isResRegion gf128KAbi p).length ≤ 1)
  frameHi := (by decide : gf128KAbi.frameHi ≤ -8)
  out_region := (by decide : ("%rdi", 2) ∈ gf128KAbi.regions)
  out_fit := by norm_num
  wins := by decide
  result_regs := (by decide : ∀ r ∈ resultRegs gf128KAbi.result, r ∈ abiRegs gf128KAbi)
  frame_fit := redLayout_frame_fit hF

/-! ## 5. The frame and the check -/

/-- **The frame size of the compiled multiplication**: `codeFrame` of the compiled template
    under `gf128KAbi` at the symbol `gf128_mul`. -/
def gf128KFrame : Nat :=
  codeFrame gf128KAbi (nfAbiNames "gf128_mul" gf128KAbi) (NFProg.ofCom gf128MulBody)

/-- The check of the GF(2^128) multiplication kernel at the frame size of its code:
    `frameCheck` of the template under `gf128KAbi`, one evaluation of the back half. -/
def gf128KCICheck : Bool :=
  frameCheck gf128KAbi (nfAbiNames "gf128_mul" gf128KAbi) (NFProg.ofCom gf128MulBody)
    gf128KPol gf128KClob

set_option linter.style.native false in
/-- **The check of the compiled multiplication at the frame of its code**: the frame with the
    red zone fits, the back half succeeds at `redLayout gf128KAbi gf128KFrame`, the layout
    passes `layoutFootRoB`, the template passes the read-only check, and the decoded block
    passes `clobOkB` at `gf128KClob`. -/
theorem gf128KCICheck_true : gf128KCICheck = true := by
  native_decide

/-- The frame of the compiled multiplication fits with its red zone. -/
theorem gf128KFrame_fit : gf128KFrame + redZone + 8 ≤ 2 ^ 64 := by
  rw [gf128KFrame]
  exact fit_of_frameCheck gf128KCICheck_true

/-- **The check of the GF(2^128) multiplication kernel** at the frame of its code. -/
theorem gf128K_check : (gf128KData gf128KFrame gf128KFrame_fit).check = true := by
  refine ProgKernelData.check_of_frameCheck
    (d := (gf128KData gf128KFrame gf128KFrame_fit).toProgKernelData) (σ := gf128KAbi)
    (by dsimp only [gf128KData, TemplateKernelData.toProgKernelData]) ?_ ?_
  · dsimp only [gf128KData, TemplateKernelData.toProgKernelData, TemplateKernelData.prog]
    rw [gf128KFrame]
  · dsimp only [gf128KData, TemplateKernelData.toProgKernelData, TemplateKernelData.prog]
    exact gf128KCICheck_true

set_option linter.style.native false in
/-- The parameters of the layout: the output array of 2 words at `RDI` and the input array of
    4 words at `RSI`. -/
theorem gf128K_ins : layoutIns gf128KAbi = [("RDI", .words 2), ("RSI", .words 4)] := by
  native_decide

/-- The argument registers of the layout are the physical registers of its parameters. -/
theorem gf128K_args : gf128KAbi.args.map (fun a => (a.reg, a.kind)) =
    [("RDI", ArgKind.words 2), ("RSI", ArgKind.words 4)].map
      fun q => (X86Backend.DecodePrinted.phys q.1, q.2) := by
  decide

/-! ## 6. The linked function -/

/-- **The linked function of the GF(2^128) multiplication**: the region-compiled template under
    `redLayout gf128KAbi gf128KFrame`, with the meaning the reference product, the frame size
    `gf128KFrame` of the code and the store policy `gf128KPol`. -/
def gf128Kernel : LinkedFn :=
  (gf128KData gf128KFrame gf128KFrame_fit).kernel gf128K_check

/-- **The code of the GF(2^128) multiplication meets the contract of its record.** -/
theorem gf128Kernel_meets : gf128Kernel.Meets :=
  TemplateKernelData.meets gf128K_check

/-- **The GF(2^128) multiplication is a linked kernel** of the out shape, with the destination
    at `%rdi`. -/
theorem gf128Kernel_linked : LinkedKernel gf128Kernel :=
  TemplateKernelData.linked (po := "RDI") gf128K_check
    ((layoutIns_redLayout _ _).trans gf128K_ins)
    ((congrArg (List.map _) (redLayout_args _ _)).trans gf128K_args)
    (by simp [gf128KData]) (by decide) rfl

/-- **The linked function of the GF(2^128) multiplication at the System V convention**: the
    code of `gf128Kernel` at the clobber set without the callee-saved registers. -/
def gf128KernelAbi : LinkedFn :=
  (gf128KData gf128KFrame gf128KFrame_fit).abiKernel gf128K_check

/-- **The code of the GF(2^128) multiplication meets the contract at the System V
    convention.** -/
theorem gf128KernelAbi_meets : gf128KernelAbi.Meets :=
  TemplateKernelData.meets_abi gf128K_check

/-- **The GF(2^128) multiplication at the System V convention is a linked kernel** of the out
    shape, with the destination at `%rdi`. -/
theorem gf128KernelAbi_linked : LinkedKernel gf128KernelAbi :=
  TemplateKernelData.linked_abi (po := "RDI") gf128K_check
    ((layoutIns_redLayout _ _).trans gf128K_ins)
    ((congrArg (List.map _) (redLayout_args _ _)).trans gf128K_args)
    (by simp [gf128KData]) (by decide) rfl

end CatCrypt.Crypto.SecureCompilation.HashTemplate.Gf128Linked
