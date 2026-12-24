/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Modify
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Value
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernelAbi

/-!
# The Poly1305 block step as a region-compiled linked function

The template `polyBlockBody` over the two arrays of the layout `polyKAbi` (the output array `o`
of 5 words at `%rdi`, the input array `s` of 10 words at `%rsi`, the result the 5 words at
`%rdi`), compiled by the region back half `compileRegion`, is the template kernel `polyKData`.
Its linked function `polyKernel` has the meaning `polyStep`: the accumulator
`(acc + m) r mod (2 ^ 130 - 5)` in 3 words and the tag in 2 words. The meaning is defined at every
two arrays of these lengths, so a call site has no bound to discharge.

The check `polyKCICheck` (the back half accepts the template, and the footprint, read-only and
clobber checks hold at the frame of the code) is a closed Boolean. The Lean kernel does not reduce
it, so the kernel and its theorems take the equation `polyKCICheck = true` as the argument `hc`;
`Poly1305Checked.polyKCICheck_true` proves it by compiled evaluation.

## Main definitions

* `polyKAbi`, `polyKFrame`, `polyKPol`, `polyKClob`: the layout at which the frame size of the
  code is read, the frame size, the store policy and the clobber set.
* `polyKRef`: the reference step on source values.
* `polyKData`: the data of the template kernel at a frame size.
* `polyKernel`, `polyKernelAbi`: the linked function, and its System V form.

## Main results

* `polyKernel_meets`, `polyKernel_linked`: the code of the kernel meets the contract of its
  record (value, frame, constant time), and the kernel is a linked kernel.
* `polyKernelAbi_meets`, `polyKernelAbi_linked`: the same at the System V convention.
* `polyKernel_sem`: the meaning at two arrays of words.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Linked

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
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
open _root_.Hax (Value)

/-! ## 1. The layout -/

/-- **The layout of the Poly1305 step** at which the frame size of the code is read: the output
    array `o` (5 words) at `%rdi`, the input array `s` (10 words) at `%rsi`, the result the 5
    words at `%rdi`, and the stack words at the displacements from `-4096` to `-8`. -/
def polyKAbi : AbiLayout :=
  AbiLayout.mk [⟨"o", "%rdi", .words 5⟩, ⟨"s", "%rsi", .words 10⟩] [] (.words "%rdi" 5)
    [] (-4096) (-8) [] []

/-- The registers the code of the step may change: every general-purpose register other than the
    stack register. -/
def polyKClob : List String :=
  ["%rax", "%rbx", "%rcx", "%rdx", "%rsi", "%rdi", "%rbp", "%r8", "%r9", "%r10", "%r11",
    "%r12", "%r13", "%r14", "%r15"]

/-- The store policy of the code of the step: the red zone of `redZone` bytes, and the out
    window of the 40 bytes of the output array at `%rdi`. -/
def polyKPol : StorePol := ⟨redZone, [("%rdi", 0, 40)]⟩

/-! ## 2. The meaning -/

/-- **The reference step on source values** of the parameters `o` and `s`: the output array
    decoded as an array of 5 words and the input array as an array of 10 words, and the five
    words of `polyStep`. -/
def polyKRef (vals : List Value) : Option (Fin 5 → BitVec 64) :=
  match vals with
  | [ov, sv] =>
      (dec (.arr 5 (.word 64)) ov).bind fun _ => (dec (.arr 10 (.word 64)) sv).map polyStep
  | _ => none

/-- The reference step returns values only on arguments of the kinds of the layout. -/
theorem polyK_ref_kinds : ∀ vals r, polyKRef vals = some r →
    vals.map valKind = polyKAbi.args.map (·.kind) := by
  intro vals r h
  unfold polyKRef at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
    simp only [List.map_cons, List.map_nil, valKind_of_dec_arr hx, valKind_of_dec_arr hy]
    rfl
  · cases h

/-! ## 3. The valuation of the layout -/

/-- The valuation of the step read off the entry state `sa`: the 10 words at `%rsi` and the 5
    words at `%rdi`. -/
def polyKVal (sa : AState) : Ctxt.Valuation polyInCtxt :=
  .cons (wordsFn sa (sa.regs "%rsi") 10) (.cons (wordsFn sa (sa.regs "%rdi") 5) .nil)

/-- The layout reads `polyKVal sa` off the entry state `sa`. -/
theorem abiValOf_polyK (sa : AState) : AbiValOf polyKAbi sa (polyKVal sa) where
  arg := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl
  reg := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩
  arr := fun v => by
    rcases v with _ | _ | ⟨⟨⟩⟩ <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **The reference step at the layout reading**: at the source values the layout reads off the
    entry state `sa`, the reference step returns the value of the template at `polyKVal sa`. -/
theorem polyK_ref_read (sa : AState) :
    polyKRef (polyKAbi.args.map (·.read sa)) = some (polyBlockBody.denote (polyKVal sa)) := by
  have hvals : polyKAbi.args.map (·.read sa) = [.array (wordsAt sa.mem (sa.regs "%rdi") 5),
      .array (wordsAt sa.mem (sa.regs "%rsi") 10)] :=
    rfl
  rw [hvals, polyKVal, polyBlockBody_value]
  simp only [polyKRef, X86Backend.LinkedFnCallee.dec_arr_wordsAt, Option.bind_some,
    Option.map_some]
  rfl

/-! ## 4. The template kernel -/

/-- **The data of the Poly1305 step kernel** at the frame size `F`, under the layout
    `redLayout polyKAbi F`. -/
def polyKData (F : Nat) (hF : F + redZone + 8 ≤ 2 ^ 64) : TemplateKernelData where
  name := "poly1305_block"
  params := [("o", .arr 5 (.word 64)), ("s", .arr 10 (.word 64))]
  Γ := polyInCtxt
  nOut := 5
  body := polyBlockBody
  layout := redLayout polyKAbi F
  clob := polyKClob
  frame := F
  pol := polyKPol
  outReg := "%rdi"
  ref := polyKRef
  val := polyKVal
  events := polyBlockBody_events JLeakParams.owned (fun _ => rfl)
  abiValOf_val sa := abiValOf_redLayout (abiValOf_polyK sa)
  regArr := by decide
  ref_read := polyK_ref_read
  ref_kinds := polyK_ref_kinds
  kinds_eq := rfl
  arity := rfl
  args_nodup := (by decide : (polyKAbi.args.map (·.reg)).Nodup)
  pubWords := rfl
  result := rfl
  bounds := rfl
  regions_nodup := (by decide : polyKAbi.regions.Nodup)
  regions_ro :=
    (by decide : (polyKAbi.regions.filter fun p => !isResRegion polyKAbi p).length ≤ 1)
  frameHi := (by decide : polyKAbi.frameHi ≤ -8)
  out_region := (by decide : ("%rdi", 5) ∈ polyKAbi.regions)
  out_fit := by norm_num
  wins := by decide
  result_regs := (by decide : ∀ r ∈ resultRegs polyKAbi.result, r ∈ abiRegs polyKAbi)
  frame_fit := redLayout_frame_fit hF

/-! ## 5. The frame and the check -/

/-- **The frame size of the compiled step**: `codeFrame` of the compiled template under
    `polyKAbi` at the symbol `poly1305_block`. -/
def polyKFrame : Nat :=
  codeFrame polyKAbi (nfAbiNames "poly1305_block" polyKAbi) (NFProg.ofCom polyBlockBody)

/-- **The check of the Poly1305 step kernel** at the frame size of its code: `frameCheck` of the
    template under `polyKAbi`, one evaluation of the back half. The frame with the red zone
    fits, the back half succeeds at `redLayout polyKAbi polyKFrame`, the layout passes
    `layoutFootRoB`, the template passes the read-only check, and the decoded block passes
    `clobOkB` at `polyKClob`. -/
def polyKCICheck : Bool :=
  frameCheck polyKAbi (nfAbiNames "poly1305_block" polyKAbi) (NFProg.ofCom polyBlockBody)
    polyKPol polyKClob

/-- The frame of the compiled step fits with its red zone. -/
theorem polyKFrame_fit (hc : polyKCICheck = true) : polyKFrame + redZone + 8 ≤ 2 ^ 64 := by
  rw [polyKFrame]
  exact fit_of_frameCheck hc

/-- The data of the kernel at the frame of its code pass the check of a template kernel. -/
theorem polyK_check (hc : polyKCICheck = true) :
    (polyKData polyKFrame (polyKFrame_fit hc)).check = true := by
  refine ProgKernelData.check_of_frameCheck
    (d := (polyKData polyKFrame (polyKFrame_fit hc)).toProgKernelData) (σ := polyKAbi)
    (by dsimp only [polyKData, TemplateKernelData.toProgKernelData]) ?_ ?_
  · dsimp only [polyKData, TemplateKernelData.toProgKernelData, TemplateKernelData.prog]
    rw [polyKFrame]
  · dsimp only [polyKData, TemplateKernelData.toProgKernelData, TemplateKernelData.prog]
    exact hc

/-- The upper case of a string from its characters. -/
theorem toUpper_eq {s t : String} (h : s.toList.map Char.toUpper = t.toList) :
    s.toUpper = t := by
  apply String.toList_injective
  rw [← h, String.toUpper, String.toList_map]

/-- The name of `%rdi` without its first character. -/
theorem drop_rdi : ("%rdi".drop 1).toString = "rdi" := by
  apply String.toList_injective
  simp

/-- The name of `%rsi` without its first character. -/
theorem drop_rsi : ("%rsi".drop 1).toString = "rsi" := by
  apply String.toList_injective
  simp

/-- The parameters of the layout: the output array of 5 words at `RDI` and the input array of
    10 words at `RSI`. -/
theorem polyK_ins : layoutIns polyKAbi = [("RDI", .words 5), ("RSI", .words 10)] := by
  have u1 : "rdi".toUpper = "RDI" := toUpper_eq (by decide)
  have u2 : "rsi".toUpper = "RSI" := toUpper_eq (by decide)
  simp only [layoutIns, polyKAbi, List.map_cons, List.map_nil, drop_rdi, drop_rsi, u1, u2]
  rfl

/-- The argument registers of the layout are the physical registers of its parameters. -/
theorem polyK_args : polyKAbi.args.map (fun a => (a.reg, a.kind)) =
    [("RDI", ArgKind.words 5), ("RSI", ArgKind.words 10)].map
      fun q => (X86Backend.DecodePrinted.phys q.1, q.2) := by
  decide

/-! ## 6. The linked function -/

/-- **The linked function of the Poly1305 step**: the region-compiled template under
    `redLayout polyKAbi polyKFrame`, with the meaning the reference step, the frame size
    `polyKFrame` of the code and the store policy `polyKPol`. -/
def polyKernel (hc : polyKCICheck = true) : LinkedFn :=
  (polyKData polyKFrame (polyKFrame_fit hc)).kernel (polyK_check hc)

/-- **The meaning of the kernel at two arrays of words**: the source value of `polyStep`. -/
theorem polyKernel_sem (hc : polyKCICheck = true) (O : Fin 5 → BitVec 64)
    (S : Fin 10 → BitVec 64) {ov sv : Value} (ho : dec (.arr 5 (.word 64)) ov = some O)
    (hs : dec (.arr 10 (.word 64)) sv = some S) :
    (polyKernel hc).sem [ov, sv] = some (arrVal (polyStep S)) := by
  change (polyKRef [ov, sv]).map arrVal = _
  simp only [polyKRef, ho, hs, Option.bind_some, Option.map_some]

/-- **The code of the Poly1305 step meets the contract of its record**: from every state of the
    precondition it halts, returns the words of the reference step, changes memory only in the
    output words and its stack words, keeps the registers outside the clobber set, and leaks the
    same trace at every two states that agree on the public data. -/
theorem polyKernel_meets (hc : polyKCICheck = true) : (polyKernel hc).Meets :=
  TemplateKernelData.meets (polyK_check hc)

/-- **The Poly1305 step is a linked kernel** of the out shape, with the destination at `%rdi`. -/
theorem polyKernel_linked (hc : polyKCICheck = true) : LinkedKernel (polyKernel hc) :=
  TemplateKernelData.linked (po := "RDI") (polyK_check hc)
    ((layoutIns_redLayout _ _).trans polyK_ins)
    ((congrArg (List.map _) (redLayout_args _ _)).trans polyK_args)
    (by simp [polyKData]) (by decide) rfl

/-- **The linked function of the Poly1305 step at the System V convention**: the code of
    `polyKernel` at the clobber set without the callee-saved registers. -/
def polyKernelAbi (hc : polyKCICheck = true) : LinkedFn :=
  (polyKData polyKFrame (polyKFrame_fit hc)).abiKernel (polyK_check hc)

/-- **The code of the Poly1305 step meets the contract at the System V convention.** -/
theorem polyKernelAbi_meets (hc : polyKCICheck = true) : (polyKernelAbi hc).Meets :=
  TemplateKernelData.meets_abi (polyK_check hc)

/-- **The Poly1305 step at the System V convention is a linked kernel** of the out shape, with
    the destination at `%rdi`. -/
theorem polyKernelAbi_linked (hc : polyKCICheck = true) : LinkedKernel (polyKernelAbi hc) :=
  TemplateKernelData.linked_abi (po := "RDI") (polyK_check hc)
    ((layoutIns_redLayout _ _).trans polyK_ins)
    ((congrArg (List.map _) (redLayout_args _ _)).trans polyK_args)
    (by simp [polyKData]) (by decide) rfl

end CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Linked