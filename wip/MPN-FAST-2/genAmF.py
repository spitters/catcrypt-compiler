import re, sys
X = '/home/user/catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/X86Backend/'
src = open(X + 'MpnAddmulU1BytesValue.lean').read()
def section(a, b):
    i = src.index(a); j = src.index(b, i)
    return src[i:j]
trip = section('/-- **One trip is `am1Trip` on the limb**', '/-! ## 5.')
loop = section('theorem amU1Dec_body', '/-! ## 7.')
halts = section('/-- **`mpn_addmul_1_u1_loop_owned` halts', 'end CatCrypt')
body = trip + '\n/-! ## 3. The loop -/\n\n' + loop + '/-! ## 4. The run of the program -/\n\n' + halts
reps = [(r'\bamU1Body_eq\b', 'amU1FBody_eq'), (r'\bamU1Body\b', 'amU1FBody'),
        (r'\bamU1Dec_body\b', 'amU1FDec_body'), (r'\bamU1Dec_pre\b', 'amU1FDec_pre'),
        (r'\bamU1Dec_post\b', 'amU1FDec_post'), (r'\bamU1Dec_21\b', 'amU1FDec_21'),
        (r'\bamU1Dec_69\b', 'amU1FDec_69'), (r'\bamU1Dec_77\b', 'amU1FDec_77'),
        (r'\bamU1Dec\b', 'amU1FDec'),
        (r'\bmA1_run\b', 'mA1F_run'), (r'\bmB1_run\b', 'mB1F_run'),
        (r'\bmA1\b', 'mA1F'), (r'\bmB1\b', 'mB1F'),
        (r'\bam1_trip\b', 'am1F_trip'), (r'\bam1_loop\b', 'am1F_loop'), (r'\bam1_halts\b', 'am1F_halts'),
        (r'\breach_body\b', 'reachF_body'), (r'\breach_pre\b', 'reachF_pre'), (r'\breach_post\b', 'reachF_post'),
        ('`mpn_addmul_1_u1_loop_owned` halts', '`mpn_addmul_1_u1_loop_owned` without the `ADC` rewrite halts')]
for a, b in reps:
    body = re.sub(a, b, body)
hdr = '''/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb `addmul_1` without the `ADC` rewrite on the address machine

The decoded program `MpnAddmulU1FShipped.amU1FDec` has run 1's prologue and epilogue and a trip
that differs from run 1's (`MpnAddmulU1BytesValue`) in the carry-outs of its two chains: each
is `adcx` of two zero words (`mA1F`, `mB1F`) in place of `adc`. The two segments give the same
words (`mA1F_run`, `mB1F_run`, through `adcx_zero`), so the trip, the loop and the run are
run 1's proofs over the new program, with run 1's invariant, prologue and epilogue.

## Main results

* `mA1F_run`, `mB1F_run`: the two chains.
* `am1F_trip`, `am1F_loop`: one trip is `am1Trip`; the loop is `am1Fold`.
* `am1F_halts`: the program halts with `am1Fold` of the entry words in `rp` and its carry limb in
  `%rax`, `%rsp` and the callee-saved registers restored.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1Shipped (amU1Pre amU1Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue
  (am1Trip mI1 mL1 mP1 mT1 mI1_run mL1_run mP1_run mT1_run AM1Sep AM1Mem SavedOK upd1 Keeps
   Keeps.refl Keeps.trans Keeps.slot Keeps.out AM1Mem.out AM1Mem.scratch am1TripRegs am1Step
   am1Fold am1Fold_succ savedOf_ok pre_run at'_at' amU1Post_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (wordsOf calleeSavedL cnt_dec ofNat_eq_zero_iff)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubBytesValue (savedOf)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

/-! ## 1. The chains -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

/-- Chain A: `%r13 := lo + %rax` (seed `CF = 0`), the carry bit by `adcx` of two zero words, into
    `%r9 := hi + kA`. -/
def mA1F : List (JInstr 64) :=
  [ .mov "%r11" (.imm 0), .mov "%r13" (.reg "%r12"), .bt "%r11" (.imm 0), .adcx "%r13" (.reg "%rax")
  , .mov "%r11" (.imm 0), .mov "%r12" (.reg "%r11"), .adcx "%r12" (.reg "%r11")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r12"), .mov "%r9" (.reg "%rcx") ]

/-- Chain B: `%r11 := r + %r13` (seed `CF = 0`), the carry bit by `adcx` of two zero words, into
    `%r9 := %r9 + kB`. -/
def mB1F : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r11" (.reg "%r10"), .bt "%rcx" (.imm 0), .adcx "%r11" (.reg "%r13")
  , .mov "%rcx" (.imm 0), .mov "%r10" (.reg "%rcx"), .adcx "%r10" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r10"), .mov "%r9" (.reg "%rcx") ]

theorem amU1FBody_eq : amU1FBody = mI1 ++ mL1 ++ mP1 ++ mA1F ++ mB1F ++ mT1 := rfl

theorem mA1F_run (sa : AState) :
    (runBlockA sa mA1F).regs "%r13" = (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).2
    ∧ (runBlockA sa mA1F).regs "%r9" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).1
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r13" → r ≠ "%r12" → r ≠ "%rcx" → r ≠ "%r9" →
        (runBlockA sa mA1F).regs r = sa.regs r)
    ∧ (runBlockA sa mA1F).mem = sa.mem := by
  simp only [mA1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem mB1F_run (sa : AState) :
    (runBlockA sa mB1F).regs "%r11" = (waddcarry (sa.regs "%r10") (sa.regs "%r13") false).2
    ∧ (runBlockA sa mB1F).regs "%r9" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r10") (sa.regs "%r13") false).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r11" → r ≠ "%r10" → r ≠ "%r9" →
        (runBlockA sa mB1F).regs r = sa.regs r)
    ∧ (runBlockA sa mB1F).mem = sa.mem := by
  simp only [mB1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

/-! ## 2. One trip -/

'''
open(sys.argv[1], 'w').write(hdr + body + 'end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FBytesValue\n')
