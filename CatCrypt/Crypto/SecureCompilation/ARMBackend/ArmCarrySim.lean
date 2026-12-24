/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmCarry

/-!
# The assembly simulation of the carry chain and the high multiply on AArch64

The one-step and block simulations of the selection `ArmCarry.armSelK` between the instruction
set `armCarryIsa` and the machine `armMach r`, and the `LprogIsa.AsmSim` they give.

The machine step `evalBMInst` leaves the zero flag unchanged at ADDS, ADCS, SUBS and SBCS, and
the step of `armCarryIsa` writes it, as the hardware does. The two zero flags are therefore
related only while a Boolean `z` holds: it is false after a flag-writing operation of the carry
chain, true after a compare, and kept by every other instruction. The carry flags are related at
every point.

## Main definitions

* `ArmFlagRelZ`: the flag relation with the zero flag related when `z` holds.
* `bmZValid`, `armZOut`: the Boolean `z` after an instruction and after a block.
* `BoundsOKK`: the index bounds of a block of `armSelK`.
* `armCarryAsmSim`: the assembly simulation at `armMach r`, for every regime `r`.

## Main results

* `armCarryIsa_step_carry`, `armCarryIsa_step_mul`, `armCarryIsa_step_mulhi`: the step equations
  of the carry chain, of `MUL` and of `MULXHI`.
* `armSelK_step`: the one-step simulation.
* `arm_asm_k`, `arm_mach_k`: the block simulation, on the block and at the machine.
* `armCarryAsmSim_halts`: an `armCarryIsa` run of a gated block from a related state gives a
  halting run of the decoded bytes.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmCarrySim

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemCast
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMulCarry
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa
open CatCrypt.Crypto.SecureCompilation.ARMBackend
open CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmEncoder
open CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmIsa
open CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmMach
open CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmCarry

/-! ## The step equations -/

/-- **The value of a source of the carry chain**: the operand has the value of the machine
    register its selection names, where XZR reads as zero. -/
theorem evalOperandN_armCarrySrc {s : LstateMF} {b : BState} (hrel : RegRel armRegs s b.get)
    {x : LOperand} {a : String} (h : armCarrySrc? x = some a) :
    evalOperandN s.prog.base.reg 64 x = some (b.get a) := by
  rcases armCarrySrc?_inv h with ⟨rfl, ha⟩ | ⟨rfl, rfl⟩
  · exact hrel.getW ha
  · simp [evalOperandN, BState.get]

/-- The state after a register write of an instruction that may write the flags: the
    destination `d` holds `v`, the counter is advanced, the carry flag is `c` and the zero flag
    is `z`. -/
def writeCZ (s : LstateMF) (d : String) (v : BitVec 64) (c z : Bool) : LstateMF :=
  { prog := { s.prog with base := { (s.prog.base.setReg d v).nextPc with cf := c } }, zf := z }

/-- **The step of the carry chain**: an operation on two sources writes its word to the
    destination, and the flags when it writes the flags. -/
theorem armCarryIsa_step_carry (P : LprogM) (op : ArmCarryOp) (d : String) (x y : LOperand)
    (s : LstateMF) {va vb : BitVec 64} (hx : evalOperandN s.prog.base.reg 64 x = some va)
    (hy : evalOperandN s.prog.base.reg 64 y = some vb) :
    armCarryIsa.step P (.Lopn [.reg d] (withWidthTag 64 op.base) [x, y], .reg none) s
      = some (writeCZ s d (op.word va vb s.prog.base.cf) (op.carry va vb s.prog.base.cf)
          (if op.setsFlags then op.word va vb s.prog.base.cf == 0 else s.zf)) := by
  have hop : armCarryOpOf? (withWidthTag 64 op.base) = some op := by
    cases op <;> decide +kernel
  have hok : mnemOk armCarryBases (.Lopn [.reg d] (withWidthTag 64 op.base) [x, y]) = true := by
    cases op <;> simp only [mnemOk] <;> decide +kernel
  rw [armCarryIsa_step]
  simp [subsetStep, isCtl, hok, armCarryExt, armCarryArgs?, hop, hx, hy, writeCZ]

/-- **The core step of the high multiply** `MULXHI:64 d, a, b`: the destination takes the high
    word of the product. -/
theorem coreStep_mulhi (P : LprogM) (d a b : String) (s : LstateMF) (va vb : BitVec 64)
    (hva : s.prog.base.reg.getW a 64 = some va) (hvb : s.prog.base.reg.getW b 64 = some vb) :
    coreStep P (.Lopn [.reg d] (withWidthTag 64 "MULXHI") [.reg a, .reg b], .reg none) s
      = some (writeCZ s d (mulHiW va vb) s.prog.base.cf s.zf) := by
  have hstrip : stripWidthTag (withWidthTag 64 "MULXHI") = "MULXHI" := by decide +kernel
  have hstep : lsemStepMem
      (.Lopn [.reg d] (withWidthTag 64 "MULXHI") [.reg a, .reg b], .reg none) s.prog.base
      = some ((s.prog.base.setReg d (mulHiW va vb)).nextPc) := by
    rw [lsemStepMem_reg, lsemStepCast_of_delegate _ _ (Or.inr rfl)]
    simp only [lsemStepMC, mulhiStruct?, hstrip, ite_true, readReg_of_getW hva, hvb]
    rfl
  have hmov : movRegArgs?
      (.Lopn [.reg d] (withWidthTag 64 "MULXHI") [.reg a, .reg b], MemTag.reg none) = none := by
    rfl
  unfold coreStep
  rw [hmov, evalInstrPMemL_lopn P _ s.prog ⟨_, _, _, rfl⟩, hstep]
  rfl

/-- **The step of the high multiply** in `armCarryIsa`. -/
theorem armCarryIsa_step_mulhi (P : LprogM) (d a b : String) (s : LstateMF) (va vb : BitVec 64)
    (hva : s.prog.base.reg.getW a 64 = some va) (hvb : s.prog.base.reg.getW b 64 = some vb) :
    armCarryIsa.step P
        (.Lopn [.reg d] (withWidthTag 64 "MULXHI") [.reg a, .reg b], .reg none) s
      = some (writeCZ s d (mulHiW va vb) s.prog.base.cf s.zf) := by
  have hok : mnemOk armCarryBases
      (.Lopn [.reg d] (withWidthTag 64 "MULXHI") [.reg a, .reg b]) = true := by
    simp only [mnemOk]; decide +kernel
  have hop : armCarryOpOf? (withWidthTag 64 "MULXHI") = none := by decide +kernel
  have hcmp : ¬ withWidthTag 64 "MULXHI" = withWidthTag 64 "CMP" := by decide +kernel
  have hext : armCarryExt
      (.Lopn [.reg d] (withWidthTag 64 "MULXHI") [.reg a, .reg b], .reg none) s = none := by
    simp [armCarryExt, armCarryArgs?, hop, armCmp, cmpArgs?, hcmp]
  rw [armCarryIsa_step]
  simp [subsetStep, isCtl, hok, hext, coreStep_mulhi P d a b s va vb hva hvb]

/-- **The step of the low multiply** in `armCarryIsa`. -/
theorem armCarryIsa_step_mul (P : LprogM) (d a b : String) (s : LstateMF) (va vb : BitVec 64)
    (hva : s.prog.base.reg.getW a 64 = some va) (hvb : s.prog.base.reg.getW b 64 = some vb) :
    armCarryIsa.step P
        (.Lopn [.reg d] (withWidthTag 64 (binOpName .mul)) [.reg a, .reg b], .reg none) s
      = some (writeCZ s d (va * vb) s.prog.base.cf s.zf) := by
  have hok : mnemOk armCarryBases
      (.Lopn [.reg d] (withWidthTag 64 (binOpName .mul)) [.reg a, .reg b]) = true := by
    simp only [mnemOk]; decide +kernel
  have hop : armCarryOpOf? (withWidthTag 64 (binOpName .mul)) = none := by decide +kernel
  have hcmp : ¬ withWidthTag 64 (binOpName .mul) = withWidthTag 64 "CMP" := by decide +kernel
  have hext : armCarryExt
      (.Lopn [.reg d] (withWidthTag 64 (binOpName .mul)) [.reg a, .reg b], .reg none) s
        = none := by
    simp [armCarryExt, armCarryArgs?, hop, armCmp, cmpArgs?, hcmp]
  rw [armCarryIsa_step]
  simp [subsetStep, isCtl, hok, hext, coreStep_binop P .mul d a b s va vb hva hvb]
  rfl

/-! ## The flag relation -/

/-- The flag relation while the zero flag is valid only if `z` holds: the zero flags agree
    when `z` holds, and the carry flags agree. -/
def ArmFlagRelZ (z : Bool) (s : LstateMF) (b : BMState) : Prop :=
  (z = true → s.zf = b.zf) ∧ s.prog.base.cf = b.regs.cf

/-- At a valid zero flag the relation is `ArmIsa.ArmFlagRel`. -/
@[simp, grind =]
theorem armFlagRelZ_true {s : LstateMF} {b : BMState} :
    ArmFlagRelZ true s b ↔ ArmFlagRel s b := by
  simp [ArmFlagRelZ, ArmFlagRel]

/-- Whether the zero flag is valid after an instruction, from its validity `z` before: not
    after ADDS, ADCS, SUBS and SBCS, always after CMP, and as before otherwise. -/
def bmZValid (z : Bool) : BMInst → Bool
  | .alu (.adds ..) | .alu (.adcs ..) | .alu (.subs ..) | .alu (.sbcs ..) => false
  | .cmp .. => true
  | _ => z

/-- The validity of the zero flag after the instruction of an operation of the carry chain. -/
@[simp, grind =]
theorem bmZValid_binst (z : Bool) (op : ArmCarryOp) (d a b : String) :
    bmZValid z (.alu (op.binst d a b)) = (!op.setsFlags && z) := by
  cases op <;> simp [bmZValid, ArmCarryOp.binst, ArmCarryOp.setsFlags]

/-- **A straight-line instruction does not read the zero flag**: from a machine state with
    another zero flag it gives the same state up to the zero flag, and the same zero flag when
    that flag is valid after it. -/
theorem evalBMInst_withZ (b : BMState) (z zf : Bool) {bi : BMInst} (h : bmStraight bi = true)
    (hz : z = true → zf = b.zf) :
    ∃ zf', evalBMInst { b with zf := zf } bi = { evalBMInst b bi with zf := zf' }
      ∧ (bmZValid z bi = true → zf' = (evalBMInst b bi).zf) := by
  cases bi
  case cmp x y => exact ⟨_, rfl, fun _ => rfl⟩
  case alu i => exact ⟨zf, rfl, fun hv => hz (by cases i <;> simp_all [bmZValid])⟩
  all_goals first | exact ⟨zf, rfl, hz⟩ | cases h

/-! ## The one-step simulation -/

/-- **A register write keeps the relations**: when the machine state `b'` differs from `b` in the
    register `d`, which holds `v` and is neither an array base nor a cell base, and in the
    flags, the state `writeCZ s d v c z` is related to `b'`. -/
theorem writeCZ_rel {arrs : List String} {sz : String → Nat} {cells : List (String × Nat)}
    {s : LstateMF} {b b' : BMState} (hrel : RegRel armRegs s b.regs.get)
    (hmem : ArmMemRel arrs sz s b) (hword : ArmWordRel cells s b) {d : String}
    (hda : d ∉ arrs) (hdc : ∀ c ∈ cells, c.1 ≠ d) (v : BitVec 64) (c z : Bool)
    (hget : ∀ r, b'.regs.get r = if r = d then v else b.regs.get r) (hm : b'.mem = b.mem) :
    RegRel armRegs (writeCZ s d v c z) b'.regs.get ∧ ArmMemRel arrs sz (writeCZ s d v c z) b'
      ∧ ArmWordRel cells (writeCZ s d v c z) b'
      ∧ (∀ a ∈ arrs, b'.regs.get a = b.regs.get a)
      ∧ (∀ c ∈ cells, b'.regs.get c.1 = b.regs.get c.1)
      ∧ FrameX 1 s (writeCZ s d v c z) := by
  have ha : ∀ a ∈ arrs, b'.regs.get a = b.regs.get a := by grind
  have hc : ∀ c ∈ cells, b'.regs.get c.1 = b.regs.get c.1 := by grind
  refine ⟨?_, ?_, ?_, ha, hc, ?_⟩
  · exact RegRel_setReg hrel d v (fun r _ => hget r)
  · intro a h
    obtain ⟨arr, harr, hat⟩ := hmem a h
    refine ⟨arr, ?_, ?_⟩
    · simpa [writeCZ] using harr
    · grind
  · intro c' h
    rw [hc c' h, hm]
    simpa [writeCZ] using hword c' h
  · exact ⟨rfl, rfl, rfl⟩

/-- The registers after the A64 instruction of an operation of the carry chain. -/
theorem get_evalBInst_binst (op : ArmCarryOp) (b : BState) {d : String} (hd : d ∈ armRegs)
    (x y r : String) :
    (evalBInst b (op.binst d x y)).get r
      = if r = d then op.word (b.get x) (b.get y) b.cf else b.get r := by
  have hdz := ne_xzr_of_armRegs hd
  grind [BState.get, BState.set, BState.setC]

/-- **The one-step simulation of `armSelCarry`**: from related states, the `armCarryIsa` step of
    a selected instruction succeeds and the result is related to the `BMInst` step, the zero
    flags while they are valid, with the array and cell base registers unchanged. -/
theorem armSelCarry_step (P : LprogM) {arrs : List String} {sz : String → Nat}
    {cells : List (String × Nat)} {i : LinstrRM} {bi : BMInst}
    (h : armSelCarry arrs cells i = some bi) (z : Bool) (s : LstateMF) (b : BMState)
    (hrel : RegRel armRegs s b.regs.get) (hmem : ArmMemRel arrs sz s b)
    (hword : ArmWordRel cells s b) (hflag : ArmFlagRelZ z s b) :
    ∃ s', armCarryIsa.step P i s = some s' ∧ RegRel armRegs s' (evalBMInst b bi).regs.get
      ∧ ArmMemRel arrs sz s' (evalBMInst b bi) ∧ ArmWordRel cells s' (evalBMInst b bi)
      ∧ ArmFlagRelZ (bmZValid z bi) s' (evalBMInst b bi)
      ∧ (∀ a ∈ arrs, (evalBMInst b bi).regs.get a = b.regs.get a)
      ∧ (∀ c ∈ cells, (evalBMInst b bi).regs.get c.1 = b.regs.get c.1) ∧ FrameX 1 s s' := by
  obtain ⟨d, x, y, a, c, hd, hda, hdc, hcase⟩ := armSelCarry_inv h
  rcases hcase with ⟨op, rfl, hx, hy, rfl⟩ | ⟨rfl, hx, hy, rfl⟩ | ⟨rfl, hx, hy, rfl⟩
  · have hget := get_evalBInst_binst op b.regs hd a c
    have hcf := ArmCarryOp.evalBInst_binst_cf op b.regs d a c
    rw [← hflag.2] at hget hcf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := writeCZ_rel (b' := evalBMInst b (.alu (op.binst d a c)))
      hrel hmem hword hda hdc (op.word (b.regs.get a) (b.regs.get c) s.prog.base.cf)
      (op.carry (b.regs.get a) (b.regs.get c) s.prog.base.cf)
      (if op.setsFlags then op.word (b.regs.get a) (b.regs.get c) s.prog.base.cf == 0
        else s.zf) hget rfl
    refine ⟨_, armCarryIsa_step_carry P op d x y s (evalOperandN_armCarrySrc hrel hx)
      (evalOperandN_armCarrySrc hrel hy), h1, h2, h3, ⟨fun hz => ?_, hcf.symm⟩, h4, h5, h6⟩
    rw [bmZValid_binst, Bool.and_eq_true, Bool.not_eq_true'] at hz
    simp only [writeCZ, hz.1, Bool.false_eq_true, ite_false]
    exact hflag.1 hz.2
  · obtain ⟨rfl, ha⟩ := armMulSrc?_inv hx
    obtain ⟨rfl, hc⟩ := armMulSrc?_inv hy
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := writeCZ_rel (b' := evalBMInst b (.alu (.mul d a c)))
      hrel hmem hword hda hdc (b.regs.get a * b.regs.get c) s.prog.base.cf s.zf
      (get_set_armRegs b.regs hd _) rfl
    exact ⟨_, armCarryIsa_step_mul P d a c s _ _ (hrel.getW ha) (hrel.getW hc), h1, h2, h3,
      ⟨hflag.1, hflag.2.trans (BState_cf_set _ _ _).symm⟩, h4, h5, h6⟩
  · obtain ⟨rfl, ha⟩ := armMulSrc?_inv hx
    obtain ⟨rfl, hc⟩ := armMulSrc?_inv hy
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := writeCZ_rel (b' := evalBMInst b (.alu (.umulh d a c)))
      hrel hmem hword hda hdc (mulHiW (b.regs.get a) (b.regs.get c)) s.prog.base.cf s.zf
      (by rw [← opUmulh_eq]; exact get_set_armRegs b.regs hd _) rfl
    exact ⟨_, armCarryIsa_step_mulhi P d a c s _ _ (hrel.getW ha) (hrel.getW hc), h1, h2, h3,
      ⟨hflag.1, hflag.2.trans (BState_cf_set _ _ _).symm⟩, h4, h5, h6⟩

/-- **The one-step simulation of `armSelK`**: `armSelX_step` for the selection with the carry
    chain and the instruction set `armCarryIsa`, the zero flags related while they are valid. -/
theorem armSelK_step (P : LprogM) {arrs : List String} {sz : String → Nat}
    {cells : List (String × Nat)} {i : LinstrRM} {bi : BMInst}
    (h : armSelK arrs sz cells i = some bi) (z : Bool) (s : LstateMF) (b : BMState)
    (hrel : RegRel armRegs s b.regs.get) (hmem : ArmMemRel arrs sz s b)
    (hword : ArmWordRel cells s b) (hflag : ArmFlagRelZ z s b)
    (hsep : ArmArrsSep arrs sz b.regs.get) (hcs : ArmCellsSep arrs sz cells b.regs.get)
    (hbd : IdxBound sz i b.regs.get) :
    ∃ s', armCarryIsa.step P i s = some s' ∧ RegRel armRegs s' (evalBMInst b bi).regs.get
      ∧ ArmMemRel arrs sz s' (evalBMInst b bi) ∧ ArmWordRel cells s' (evalBMInst b bi)
      ∧ ArmFlagRelZ (bmZValid z bi) s' (evalBMInst b bi)
      ∧ (∀ a ∈ arrs, (evalBMInst b bi).regs.get a = b.regs.get a)
      ∧ (∀ c ∈ cells, (evalBMInst b bi).regs.get c.1 = b.regs.get c.1) ∧ FrameX 1 s s' := by
  unfold armSelK at h
  split at h
  · rename_i hc
    cases h
    exact armSelCarry_step P hc z s b hrel hmem hword hflag
  · obtain ⟨zf', he, hz'⟩ := evalBMInst_withZ b z s.zf (armSelX_straight h) hflag.1
    obtain ⟨s', hs, h1, h2, h3, h4, h5, h6, h7⟩ :=
      armSelX_step P h s { b with zf := s.zf } hrel hmem hword ⟨rfl, hflag.2⟩ hsep hcs hbd
    rw [he] at h1 h2 h3 h4 h5 h6
    exact ⟨s', armCarryIsa_step_of_armIsa P hs, h1, h2, h3,
      ⟨fun hv => h4.1.trans (hz' hv), h4.2⟩, h5, h6, h7⟩

/-! ## The block simulation -/

/-- **The index bounds of a block of `armSelK`**: along the machine run of the selected block,
    each array load or store has its index below the size of its array. -/
def BoundsOKK (arrs : List String) (sz : String → Nat) (cells : List (String × Nat)) :
    List LinstrRM → BMState → Prop
  | [], _ => True
  | i :: is, b => IdxBound sz i b.regs.get ∧
      ∀ bi, armSelK arrs sz cells i = some bi → BoundsOKK arrs sz cells is (evalBMInst b bi)

/-- **The Asm lemma of the AArch64 fragment with the carry chain.** From related states, with
    the layouts and in-range indices along the run, the `armCarryIsa` run of a block that
    `armSelK` maps to `bs` succeeds and ends related to `runBMBlock b bs`, the zero flags when
    they are valid after `bs`. -/
theorem arm_asm_k (P : LprogM) (arrs : List String) (sz : String → Nat)
    (cells : List (String × Nat)) (is : List LinstrRM) :
    ∀ (bs : List BMInst), is.mapM (armSelK arrs sz cells) = some bs →
      ∀ (z : Bool) (s : LstateMF) (b : BMState), RegRel armRegs s b.regs.get →
        ArmMemRel arrs sz s b → ArmWordRel cells s b → ArmFlagRelZ z s b →
        ArmArrsSep arrs sz b.regs.get → ArmCellsSep arrs sz cells b.regs.get →
        BoundsOKK arrs sz cells is b →
        ∃ s', armCarryIsa.runL P is s = some s' ∧ RegRel armRegs s' (runBMBlock b bs).regs.get
          ∧ ArmMemRel arrs sz s' (runBMBlock b bs) ∧ ArmWordRel cells s' (runBMBlock b bs)
          ∧ ArmFlagRelZ (bs.foldl bmZValid z) s' (runBMBlock b bs)
          ∧ FrameX is.length s s' := by
  induction is with
  | nil =>
      intro bs h z s b hrel hmem hword hflag _ _ _
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h
      exact ⟨s, rfl, hrel, hmem, hword, hflag, rfl, rfl, rfl⟩
  | cons i is ih =>
      intro bs h z s b hrel hmem hword hflag hsep hcs hbd
      simp only [List.mapM_cons, bind, pure] at h
      obtain ⟨bi, hi, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs', hs, h''⟩ := Option.bind_eq_some_iff.mp h'
      cases h''
      obtain ⟨s1, hs1, hrel1, hmem1, hword1, hflag1, hbase1, hcell1, a1, b1, k1⟩ :=
        armSelK_step P hi z s b hrel hmem hword hflag hsep hcs hbd.1
      obtain ⟨s2, hs2, hrel2, hmem2, hword2, hflag2, a2, b2, k2⟩ :=
        ih bs' hs _ s1 (evalBMInst b bi) hrel1 hmem1 hword1 hflag1
          (ArmArrsSep_congr hsep hbase1) (ArmCellsSep_congr hcs hbase1 hcell1) (hbd.2 bi hi)
      refine ⟨s2, ?_, hrel2, hmem2, hword2, hflag2, a2.trans a1, b2.trans b1, ?_⟩
      · simp only [Isa.runL, hs1, Option.bind_some, hs2]
      · rw [k2, k1, List.length_cons]; omega

/-- An instruction selected by `armSelK` is straight-line. -/
theorem armSelK_straight {arrs : List String} {sz : String → Nat} {cells : List (String × Nat)}
    {i : LinstrRM} {bi : BMInst} (h : armSelK arrs sz cells i = some bi) :
    bmStraight bi = true := by
  unfold armSelK at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨d, x, y, a, b, -, -, -, ⟨op, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ :=
      armSelCarry_inv hc <;> rfl
  · exact armSelX_straight h

/-- The instructions of a block selected by `armSelK` are straight-line. -/
theorem armSelK_straight_block {arrs : List String} {sz : String → Nat}
    {cells : List (String × Nat)} (is : List LinstrRM) :
    ∀ (bs : List BMInst), is.mapM (armSelK arrs sz cells) = some bs →
      ∀ bi ∈ bs, bmStraight bi = true := by
  induction is with
  | nil => simp
  | cons i is ih =>
      intro bs h
      simp only [List.mapM_cons, bind, pure] at h
      obtain ⟨bi, hi, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs', hs, h''⟩ := Option.bind_eq_some_iff.mp h'
      cases h''
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact armSelK_straight hi
      · exact ih bs' hs x hx

/-- **The decode-and-step simulation of the AArch64 fragment with the carry chain**: the bytes
    of the selected block followed by `RET` decode at `armMach r`, the `armCarryIsa` run
    succeeds, and the decoded program halts in a related state. -/
theorem arm_mach_k (r : ArmRegime) (P : LprogM) (arrs : List String) (sz : String → Nat)
    (cells : List (String × Nat)) (is : List LinstrRM) (bs : List BMInst)
    (h : is.mapM (armSelK arrs sz cells) = some bs) (z : Bool) (s : LstateMF) (b : BMState)
    (hrel : RegRel armRegs s b.regs.get) (hmem : ArmMemRel arrs sz s b)
    (hword : ArmWordRel cells s b) (hflag : ArmFlagRelZ z s b)
    (hsep : ArmArrsSep arrs sz b.regs.get) (hcs : ArmCellsSep arrs sz cells b.regs.get)
    (hbd : BoundsOKK arrs sz cells is b) :
    (armMach r).decode (encodeBMBlock armAlloc bs ++ ArmAbiEncoder.encRet)
        = some (bs.map .op ++ [.ret]) ∧
    ∃ s' b', armCarryIsa.runL P is s = some s'
      ∧ (armMach r).Halts (bs.map .op ++ [.ret]) 0 b b'
      ∧ (armMach r).RunL (fun _ _ => True) (bs.map .op ++ [.ret]) 0 b
          ((armMach r).blockLeak b bs) b'
      ∧ RegRel armRegs s' b'.regs.get ∧ ArmMemRel arrs sz s' b' ∧ ArmWordRel cells s' b'
      ∧ ArmFlagRelZ (bs.foldl bmZValid z) s' b' ∧ FrameX is.length s s' := by
  obtain ⟨s', hs', h1, h2, h3, h4, h5⟩ :=
    arm_asm_k P arrs sz cells is bs h z s b hrel hmem hword hflag hsep hcs hbd
  have hst := armSelK_straight_block is bs h
  exact ⟨decodeArmProg_block _ _ decodeArmProg_encRet _ _ (armSelK_decodeBlock is bs h), s',
    runBMBlock b bs, hs', armMach_halts_block r bs hst b, armMach_runL_block r bs hst b,
    h1, h2, h3, h4, h5⟩

/-! ## The assembly simulation -/

variable (arrs : List String) (sz : String → Nat) (cells : List (String × Nat))

/-- The gate of the fragment with the carry chain: the selection maps every instruction. -/
def armCarryGate (is : List LinstrRM) : Bool := (is.mapM (armSelK arrs sz cells)).isSome

/-- The encoder of the fragment with the carry chain: the bytes of the selected block followed
    by the bytes of `RET`, and no byte for a block outside the gate. -/
def armCarryEncode (is : List LinstrRM) : List (BitVec 8) :=
  match is.mapM (armSelK arrs sz cells) with
  | some bs => encodeBMBlock armAlloc bs ++ ArmAbiEncoder.encRet
  | none => []

/-- Whether the zero flag is valid after a block, from its validity `z` at entry. -/
def armZOut (z : Bool) (is : List LinstrRM) : Bool :=
  match is.mapM (armSelK arrs sz cells) with
  | some bs => bs.foldl bmZValid z
  | none => false

/-- **The assembly simulation of AArch64 with the carry chain** at the machine `armMach r`, for
    the straight-line blocks of `armCarryIsa` that `armSelK arrs sz cells` maps. The Boolean `z`
    says whether the zero flags are related at entry; at the end they are related when
    `armZOut arrs sz cells z is` holds. The other relations are those of
    `ArmAsmSim.armAsmSim`. -/
def armCarryAsmSim (r : ArmRegime) (P : LprogM) (z : Bool) :
    AsmSim (armCarryIsa.straightSem P) (armMach r) where
  gate := armCarryGate arrs sz cells
  encode := armCarryEncode arrs sz cells
  Pre := fun is s b => RegRel armRegs s b.regs.get ∧ ArmMemRel arrs sz s b
    ∧ ArmWordRel cells s b ∧ ArmFlagRelZ z s b ∧ ArmArrsSep arrs sz b.regs.get
    ∧ ArmCellsSep arrs sz cells b.regs.get ∧ BoundsOKK arrs sz cells is b
  Post := fun is s _ s' b' => RegRel armRegs s' b'.regs.get ∧ ArmMemRel arrs sz s' b'
    ∧ ArmWordRel cells s' b' ∧ ArmFlagRelZ (armZOut arrs sz cells z is) s' b'
    ∧ FrameX is.length s s'
  sim := by
    intro is hg s b s' ⟨hrel, hmem, hword, hflag, hsep, hcs, hbd⟩ hrun
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hg
    obtain ⟨hdec, t, b', ht, hh, -, h1, h2, h3, h4, h5⟩ :=
      arm_mach_k r P arrs sz cells is bs hbs z s b hrel hmem hword hflag hsep hcs hbd
    have hst : t = s' := Option.some.inj (ht.symm.trans hrun)
    subst hst
    refine ⟨bs.map .op ++ [.ret], b', ?_, hh, h1, h2, h3, ?_, h5⟩
    · simp only [armCarryEncode, hbs]
      exact hdec
    · simpa only [armZOut, hbs] using h4

/-- **An `armCarryIsa` run of a gated block gives a halting run of its bytes at
    `armMach r`.** -/
theorem armCarryAsmSim_halts (r : ArmRegime) (P : LprogM) (z : Bool) {is : List LinstrRM}
    (hg : armCarryGate arrs sz cells is = true) {s s' : LstateMF} {b : BMState}
    (hpre : (armCarryAsmSim arrs sz cells r P z).Pre is s b)
    (hrun : armCarryIsa.runL P is s = some s') :
    ∃ prog b', (armMach r).decode (armCarryEncode arrs sz cells is) = some prog
      ∧ (armMach r).Halts prog 0 b b' :=
  (armCarryAsmSim arrs sz cells r P z).halts hg hpre hrun

end CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmCarrySim
