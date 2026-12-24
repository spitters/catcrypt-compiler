/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmAsmSim

/-!
# The carry chain and the high multiply on AArch64

The A64 instructions ADDS, ADCS, ADC, SUBS, SBCS, SBC, MUL and UMULH as an extension of the
instruction set `ArmIsa.armIsa`: the operations on words and on the carry flag, the instruction
set `armCarryIsa`, the selection `armSelK` and the byte round trip of the selected
instructions.

The mnemonic bases are those of the x86 lowering: `ADDS`, `ADCX`, `ADC`, `SUBS`, `SBB`, `SBC`
and, for UMULH, `MULXHI`. The selected instructions have two sources and use the carry flag
`cf` of the state. That flag is the A64 flag C, as in `ArmIsa.armCmp`: after a subtraction it is
set when there is no borrow, the complement of the x86 flag CF. The A64 ADC and SBC leave the
flags unchanged, whereas the x86 ADC and SBB write them; ADCS and SBCS are the forms that
write the flags.

The Arm architecture manual gives ADCS as
`(result, nzcv) = AddWithCarry(operand1, operand2, PSTATE.C)`, and SBCS as the same call at
`NOT(operand2)`. The function `AddWithCarry` returns the low bits of
`UInt(x) + UInt(y) + UInt(carry_in)` and sets C when the unsigned value of these bits differs
from the sum.

## Main definitions

* `ArmCarryOp`: the six operations of the carry chain, with the mnemonic base, the A64
  instruction, the result word and the flag C.
* `armCarryIsa`: the instruction set with the carry chain and the high multiply.
* `armSelCarry`, `armSelK`: the selection of the new instructions, and that selection followed
  by `ArmIsa.armSelX`.

## Main results

* `addWithCarry_value`, `subWithBorrow_value`, `mul_umulh_value`: the integer equations.
* `ArmCarryOp.evalBInst_binst`: the A64 instruction writes the word and the flag of the
  operation.
* `armCarryIsa_step_of_armIsa`: a step of `armIsa` is a step of `armCarryIsa`.
* `armSelK_decode`, `armSelK_decodeBlock`: the byte round trip.

## References

* Arm, *Arm A64 Instruction Set Architecture* (DDI 0602), instruction ADCS and the shared
  pseudocode function `AddWithCarry`,
  <https://developer.arm.com/documentation/ddi0602/latest/Base-Instructions/>
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmCarry

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa
open CatCrypt.Crypto.SecureCompilation.ARMBackend
open CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmEncoder
open CatCrypt.Crypto.SecureCompilation.ARMBackend.SailArmDecoder
open CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmIsa

/-! ## The integer equations of the A64 operations -/

/-- The word and the carry of `addWithCarry` are those of the carry chain. -/
theorem addWithCarry_eq (a b : BitVec 64) (c : Bool) :
    addWithCarry a b c
      = (addCarryWord a b (BitVec.ofBool c), carryOutBit a b (BitVec.ofBool c) == 1) := by
  have h1 : (BitVec.ofBool c).toNat = if c then 1 else 0 := by cases c <;> rfl
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) ?_
  · simp only [addWithCarry, addCarryWord, h1, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [addWithCarry, carryOutBit, h1]
    split <;> grind

/-- The word of `subWithBorrow` is that of the borrow chain at the borrow `!c`, and its carry is
    the absence of a borrow. -/
theorem subWithBorrow_eq (a b : BitVec 64) (c : Bool) :
    subWithBorrow a b c
      = (subBorrowWord a b (BitVec.ofBool !c), borrowOutBit a b (BitVec.ofBool !c) == 0) := by
  have h1 : (BitVec.ofBool !c).toNat = if c then 0 else 1 := by cases c <;> rfl
  have ha := a.isLt
  have hb := b.isLt
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) ?_
  · simp only [subWithBorrow, addWithCarry, subBorrowWord, h1, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_not]
    cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · simp only [subWithBorrow, addWithCarry, borrowOutBit, h1, BitVec.toNat_not]
    rw [Bool.eq_iff_iff]
    cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split <;>
      simp <;> omega

/-- **The value of ADCS**: the result and the carry out represent the sum of the operands and
    the carry in. -/
theorem addWithCarry_value (a b : BitVec 64) (c : Bool) :
    (addWithCarry a b c).1.toNat + 2 ^ 64 * (addWithCarry a b c).2.toNat
      = a.toNat + b.toNat + c.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hc : (if c then 1 else 0) = c.toNat := by cases c <;> rfl
  have hc1 := c.toNat_le
  simp only [addWithCarry, hc, BitVec.toNat_ofNat]
  by_cases h : a.toNat + b.toNat + c.toNat ≥ 2 ^ 64
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- **The value of SBCS**: the result, the subtrahend and the borrow in sum to the minuend
    and the borrow out, where a borrow is the complement of the flag C. -/
theorem subWithBorrow_value (a b : BitVec 64) (c : Bool) :
    (subWithBorrow a b c).1.toNat + b.toNat + (!c).toNat
      = a.toNat + 2 ^ 64 * (!(subWithBorrow a b c).2).toNat := by
  have hb := b.isLt
  have h := addWithCarry_value a (~~~ b) c
  have h1 : (!c).toNat + c.toNat = 1 := by cases c <;> rfl
  have h2 : (!(subWithBorrow a b c).2).toNat + (subWithBorrow a b c).2.toNat = 1 := by
    cases (subWithBorrow a b c).2 <;> rfl
  rw [BitVec.toNat_not] at h
  simp only [subWithBorrow] at h2 ⊢
  omega

/-- The word of UMULH is the high word `mulHiW`. -/
theorem opUmulh_eq (a b : BitVec 64) : opUmulh a b = mulHiW a b := by
  simp only [opUmulh, mulHiW, Nat.shiftRight_eq_div_pow]

/-- **The value of MUL and UMULH**: the two words represent the full product. -/
theorem mul_umulh_value (a b : BitVec 64) :
    (opMul a b).toNat + 2 ^ 64 * (opUmulh a b).toNat = a.toNat * b.toNat := by
  have hlt : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hlt
  simp only [opMul, opUmulh, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hdiv]
  exact Nat.mod_add_div _ _

/-! ## The operations of the carry chain -/

/-- The operations of the carry chain. -/
inductive ArmCarryOp where
  /-- ADDS: addition that writes the flags. -/
  | adds
  /-- ADCS: addition with the carry in, that writes the flags. -/
  | adcs
  /-- ADC: addition with the carry in. -/
  | adc
  /-- SUBS: subtraction that writes the flags. -/
  | subs
  /-- SBCS: subtraction with the borrow in, that writes the flags. -/
  | sbcs
  /-- SBC: subtraction with the borrow in. -/
  | sbc
  deriving DecidableEq, Repr

namespace ArmCarryOp

/-- All operations. -/
def all : List ArmCarryOp := [.adds, .adcs, .adc, .subs, .sbcs, .sbc]

/-- The list `all` has every operation. -/
theorem mem_all (op : ArmCarryOp) : op ∈ all := by
  cases op <;> decide

/-- The mnemonic base of an operation. -/
def base : ArmCarryOp → String
  | adds => "ADDS"
  | adcs => "ADCX"
  | adc => "ADC"
  | subs => "SUBS"
  | sbcs => "SBB"
  | sbc => "SBC"

/-- The A64 instruction of an operation. -/
def binst (op : ArmCarryOp) (d a b : String) : BInst :=
  match op with
  | adds => .adds d a b
  | adcs => .adcs d a b
  | adc => .adc d a b
  | subs => .subs d a b
  | sbcs => .sbcs d a b
  | sbc => .sbc d a b

/-- Whether an operation writes the flags. -/
def setsFlags : ArmCarryOp → Bool
  | adds | adcs | subs | sbcs => true
  | adc | sbc => false

/-- The carry in of an addition and the borrow in of a subtraction, from the flag C. -/
def carryIn (op : ArmCarryOp) (c : Bool) : BitVec 1 :=
  match op with
  | adds | subs => 0
  | adcs | adc => BitVec.ofBool c
  | sbcs | sbc => BitVec.ofBool !c

/-- The result word of an operation at the flag C. -/
def word (op : ArmCarryOp) (a b : BitVec 64) (c : Bool) : BitVec 64 :=
  match op with
  | adds | adcs | adc => addCarryWord a b (op.carryIn c)
  | subs | sbcs | sbc => subBorrowWord a b (op.carryIn c)

/-- The flag C after an operation: the carry out of an addition, the absence of a borrow of a
    subtraction, and the flag before the operation when the operation writes no flags. -/
def carry (op : ArmCarryOp) (a b : BitVec 64) (c : Bool) : Bool :=
  match op with
  | adds | adcs => carryOutBit a b (op.carryIn c) == 1
  | subs | sbcs => borrowOutBit a b (op.carryIn c) == 0
  | adc | sbc => c

/-- **The step of the A64 instruction of an operation**: it writes the word of the operation,
    and the flag C when the operation writes the flags. -/
@[grind =]
theorem evalBInst_binst (op : ArmCarryOp) (s : BState) (d a b : String) :
    evalBInst s (op.binst d a b)
      = if op.setsFlags then
          s.setC d (op.word (s.get a) (s.get b) s.cf) (op.carry (s.get a) (s.get b) s.cf)
        else s.set d (op.word (s.get a) (s.get b) s.cf) := by
  cases op <;> simp [binst, evalBInst, setsFlags, word, carry, carryIn, addWithCarry_eq,
    subWithBorrow_eq]

/-- The flag C after the A64 instruction of an operation. -/
@[simp, grind =]
theorem evalBInst_binst_cf (op : ArmCarryOp) (s : BState) (d a b : String) :
    (evalBInst s (op.binst d a b)).cf = op.carry (s.get a) (s.get b) s.cf := by
  rw [evalBInst_binst]
  cases op <;> simp [setsFlags, carry, BState_cf_set]

end ArmCarryOp

/-! ## The instruction set -/

/-- The mnemonic bases of the carry chain and of the high multiply. -/
def armCarryNewBases : List String := ArmCarryOp.all.map ArmCarryOp.base ++ ["MULXHI"]

/-- The mnemonic bases of the extended alphabet. -/
def armCarryBases : List String := armBases ++ armCarryNewBases

/-- The operation whose 64-bit mnemonic is `opn`. -/
def armCarryOpOf? (opn : String) : Option ArmCarryOp :=
  ArmCarryOp.all.find? (fun op => withWidthTag 64 op.base == opn)

/-- The inversion of `armCarryOpOf?`. -/
theorem armCarryOpOf?_eq_some {opn : String} {op : ArmCarryOp} (h : armCarryOpOf? opn = some op) :
    opn = withWidthTag 64 op.base := by
  unfold armCarryOpOf? at h
  have hp := List.find?_some h
  exact (beq_iff_eq.mp hp).symm

/-- The operation, the destination and the sources of an instruction of the carry chain:
    a register destination, two sources and the register tag. -/
def armCarryArgs? : LinstrRM → Option (ArmCarryOp × String × LOperand × LOperand)
  | (.Lopn [.reg d] opn [x, y], .reg none) => (armCarryOpOf? opn).map (fun op => (op, d, x, y))
  | _ => none

/-- **The flag-writing arm of the step**: an instruction of the carry chain writes its word
    to the destination, and the carry flag and the zero flag of the result when the operation
    writes the flags; any other instruction is left to the compare `armCmp`. -/
def armCarryExt (i : LinstrRM) (s : LstateMF) : Option (Option LstateMF) :=
  match armCarryArgs? i with
  | some (op, d, x, y) =>
      some (match evalOperandN s.prog.base.reg 64 x, evalOperandN s.prog.base.reg 64 y with
        | some va, some vb =>
            let v := op.word va vb s.prog.base.cf
            some { prog := { s.prog with base := { (s.prog.base.setReg d v).nextPc with
                     cf := op.carry va vb s.prog.base.cf } },
                   zf := if op.setsFlags then v == 0 else s.zf }
        | _, _ => none)
  | none => armCmp i s

/-- The A64 mnemonic of a mnemonic base of the alphabet `armCarryBases`. -/
def armCarryMnemOfBase : String → Option CT.ArmMnem
  | "ADDS" => some .adds
  | "ADCX" => some .adcs
  | "ADC" => some .adc
  | "SUBS" => some .subs
  | "SBB" => some .sbcs
  | "SBC" => some .sbc
  | "MULXHI" => some .umulh
  | base => armMnemOfBase base

/-- The leakage regime with `PSTATE.DIT = 1` on the extended alphabet, every operand observable
    for a base outside it. -/
def armCarryLeaksOperands (base : String) : Bool :=
  ((armCarryMnemOfBase base).map CT.ArmMnem.leaksOperands).getD true

/-- The immediates of the extended alphabet: a source of an instruction of the carry chain
    is the immediate zero, encoded as XZR, and the other bases have the immediates
    `armImmFits`. -/
def armCarryImmFits (base : String) (k : Nat) (v : Int) : Bool :=
  if (ArmCarryOp.all.map ArmCarryOp.base).contains base then (k == 1 || k == 2) && v == 0
  else armImmFits base k v

/-- The AArch64 data with the leakage regime, the alphabet and the immediates of the carry
    chain and the high multiply. -/
def armCarryData : IsaData :=
  { armData with
    leaksOperands := armCarryLeaksOperands
    supports := fun base => armCarryBases.contains base
    immFits := armCarryImmFits }

/-- **The AArch64 instruction set with the carry chain and the high multiply.** -/
def armCarryIsa : Isa where
  toIsaData := armCarryData
  step := subsetStep armCarryBases armCond armCarryExt
  condEval := armCond
  step_ctl := subsetStep_ctl armCarryBases armCond armCarryExt

/-- The unfolding lemma of the step of `armCarryIsa`. -/
theorem armCarryIsa_step :
    armCarryIsa.step = subsetStep armCarryBases armCond armCarryExt := rfl

/-- No base of the extended alphabet leaks its data operands under `PSTATE.DIT = 1`. -/
theorem armCarryIsa_leaksOperands_bases :
    ∀ b ∈ armCarryBases, armCarryIsa.leaksOperands b = false := by
  decide

/-- An instruction of the alphabet of `armIsa` is outside the carry chain. -/
theorem armCarryArgs?_of_armBases {i : LinstrRM} (h : mnemOk armBases i.fst = true) :
    armCarryArgs? i = none := by
  have hall : ∀ op : ArmCarryOp, armBases.contains (stripWidthTag (withWidthTag 64 op.base))
      = false := by
    intro op; cases op <;> decide +kernel
  unfold armCarryArgs?
  split
  · rename_i d opn x y
    cases ho : armCarryOpOf? opn with
    | none => rfl
    | some op =>
        rw [armCarryOpOf?_eq_some ho] at h
        exact absurd h (by simp only [mnemOk, hall op, Bool.false_eq_true, not_false_iff])
  · rfl

/-- **Extension**: a step of `armIsa` is a step of `armCarryIsa`. -/
theorem armCarryIsa_step_of_armIsa (P : LprogM) {i : LinstrRM} {s s' : LstateMF}
    (h : armIsa.step P i s = some s') : armCarryIsa.step P i s = some s' := by
  rw [armIsa_step] at h
  rw [armCarryIsa_step]
  unfold subsetStep at h ⊢
  by_cases hctl : isCtl i.fst = true
  · simpa only [hctl, ite_true] using h
  simp only [hctl] at h ⊢
  by_cases hok : mnemOk armBases i.fst = true
  · have hok' : mnemOk armCarryBases i.fst = true := by
      unfold mnemOk at hok ⊢
      split at hok
      · simp only [armCarryBases, List.contains_iff_mem, List.mem_append] at hok ⊢
        exact Or.inl hok
      · cases hok
    have hext : armCarryExt i s = armCmp i s := by
      simp only [armCarryExt, armCarryArgs?_of_armBases hok]
    simpa only [hok, hok', hext, ite_true] using h
  · simp only [hok] at h
    by_cases hk : isKeep i.fst = true
    · have hok' : mnemOk armCarryBases i.fst = false := by
        obtain ⟨i, tag⟩ := i
        cases i with
        | Lopn dsts opn srcs =>
            have he : opn = "KEEP" := beq_iff_eq.mp hk
            subst he
            simp only [mnemOk]
            decide +kernel
        | _ => rfl
      simpa only [hok', hk, Bool.false_eq_true, ite_true, ite_false] using h
    · simp only [hk, Bool.false_eq_true, ite_false] at h
      cases h

/-! ## The selection -/

/-- The register of a source of the carry chain: a register of `armRegs`, or XZR for the
    immediate zero. -/
def armCarrySrc? : LOperand → Option String
  | .reg r => if r ∈ armRegs then some r else none
  | .imm k => if k = 0 then some "xzr" else none
  | _ => none

/-- The register of a source of a multiply: a register of `armRegs`. -/
def armMulSrc? : LOperand → Option String
  | .reg r => if r ∈ armRegs then some r else none
  | _ => none

/-- The A64 instruction of a 64-bit mnemonic of the carry chain, of `MUL` or of `MULXHI`. -/
def armCarryBinst? (opn d : String) (x y : LOperand) : Option BInst :=
  match armCarryOpOf? opn with
  | some op => (armCarrySrc? x).bind (fun a => (armCarrySrc? y).map (fun b => op.binst d a b))
  | none =>
      (armMulSrc? x).bind (fun a => (armMulSrc? y).bind (fun b =>
        if opn = withWidthTag 64 (binOpName .mul) then some (.mul d a b)
        else if opn = withWidthTag 64 "MULXHI" then some (.umulh d a b)
        else none))

/-- **The AArch64 selection of the carry chain and the multiplies** over the arrays `arrs` and
    the cells `cells`: a two-source instruction with the register tag, whose destination is in
    `armRegs` and is neither an array base nor a cell base. -/
def armSelCarry (arrs : List String) (cells : List (String × Nat)) : LinstrRM → Option BMInst
  | (.Lopn [.reg d] opn [x, y], .reg none) =>
      if d ∈ armRegs ∧ d ∉ arrs ∧ (∀ c ∈ cells, c.1 ≠ d) then
        (armCarryBinst? opn d x y).map .alu
      else none
  | _ => none

/-- **The AArch64 selection with the carry chain**: `armSelCarry`, and otherwise `armSelX`. -/
def armSelK (arrs : List String) (sz : String → Nat) (cells : List (String × Nat))
    (i : LinstrRM) : Option BMInst :=
  match armSelCarry arrs cells i with
  | some bi => some bi
  | none => armSelX arrs sz cells i

/-- The inversion of `armCarrySrc?`. -/
theorem armCarrySrc?_inv {x : LOperand} {a : String} (h : armCarrySrc? x = some a) :
    (x = .reg a ∧ a ∈ armRegs) ∨ (x = .imm 0 ∧ a = "xzr") := by
  unfold armCarrySrc? at h
  grind

/-- The inversion of `armMulSrc?`. -/
theorem armMulSrc?_inv {x : LOperand} {a : String} (h : armMulSrc? x = some a) :
    x = .reg a ∧ a ∈ armRegs := by
  unfold armMulSrc? at h
  grind

/-- **The inversion of the selection**: a selected instruction is an operation of the carry
    chain on registers or zeros, a `MUL` of registers or a `MULXHI` of registers. -/
theorem armSelCarry_inv {arrs : List String} {cells : List (String × Nat)} {i : LinstrRM}
    {bi : BMInst} (h : armSelCarry arrs cells i = some bi) :
    ∃ d x y a b, d ∈ armRegs ∧ d ∉ arrs ∧ (∀ c ∈ cells, c.1 ≠ d) ∧
      ((∃ op : ArmCarryOp,
          i = (.Lopn [.reg d] (withWidthTag 64 op.base) [x, y], .reg none)
          ∧ armCarrySrc? x = some a ∧ armCarrySrc? y = some b ∧ bi = .alu (op.binst d a b))
        ∨ (i = (.Lopn [.reg d] (withWidthTag 64 (binOpName .mul)) [x, y], .reg none)
          ∧ armMulSrc? x = some a ∧ armMulSrc? y = some b ∧ bi = .alu (.mul d a b))
        ∨ (i = (.Lopn [.reg d] (withWidthTag 64 "MULXHI") [x, y], .reg none)
          ∧ armMulSrc? x = some a ∧ armMulSrc? y = some b ∧ bi = .alu (.umulh d a b))) := by
  unfold armSelCarry at h
  split at h
  · rename_i d opn x y
    split at h
    · rename_i hc
      obtain ⟨bb, hbb, rfl⟩ := Option.map_eq_some_iff.mp h
      unfold armCarryBinst? at hbb
      split at hbb
      · rename_i op ho
        obtain ⟨a, ha, hbb⟩ := Option.bind_eq_some_iff.mp hbb
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hbb
        exact ⟨d, x, y, a, b, hc.1, hc.2.1, hc.2.2,
          Or.inl ⟨op, by rw [armCarryOpOf?_eq_some ho], ha, hb, rfl⟩⟩
      · obtain ⟨a, ha, hbb⟩ := Option.bind_eq_some_iff.mp hbb
        obtain ⟨b, hb, hbb⟩ := Option.bind_eq_some_iff.mp hbb
        refine ⟨d, x, y, a, b, hc.1, hc.2.1, hc.2.2, Or.inr ?_⟩
        split at hbb
        · rename_i ho
          cases hbb
          exact Or.inl ⟨by rw [ho], ha, hb, rfl⟩
        · split at hbb
          · rename_i ho
            cases hbb
            exact Or.inr ⟨by rw [ho], ha, hb, rfl⟩
          · cases hbb
    · cases h
  · cases h

/-! ## The byte round trip -/

/-- The flag-writing shifted-register ADD and SUB words with a destination other than XZR
    are outside the memory-and-branch classes; at XZR the SUBS word is the compare CMP. -/
theorem memNone_addsubX_flags (op d n m : Nat) (hd : d % 32 ≠ 31) :
    (leWord (encAddSubX op 1 d n m)).bind decodeMemWord = none := by
  have hw : 0x80000000 + (op % 2) * 0x40000000 + (1 % 2) * 0x20000000 + 0x0b000000
      + (m % 32) * 0x10000 + (n % 32) * 0x20 + (d % 32) < 2 ^ 32 := by omega
  rw [encAddSubX, leWord_wordLE _ hw, Option.bind_some]
  unfold decodeMemWord fldImms fldRd
  repeat rw [ite_eq_right (by omega)]

/-- The add and subtract words with carry are outside the memory-and-branch classes. -/
theorem memNone_addSubCarry (op s d n m : Nat) :
    (leWord (encAddSubCarry op s d n m)).bind decodeMemWord = none := by
  have hw : 0x80000000 + (op % 2) * 0x40000000 + (s % 2) * 0x20000000 + 0x1a000000
      + (m % 32) * 0x10000 + (n % 32) * 0x20 + (d % 32) < 2 ^ 32 := by omega
  rw [encAddSubCarry, leWord_wordLE _ hw, Option.bind_some]
  unfold decodeMemWord fldImms fldRd
  repeat rw [ite_eq_right (by omega)]

/-- The multiply-add words are outside the memory-and-branch classes. -/
theorem memNone_madd (d n m a : Nat) :
    (leWord (encMadd d n m a)).bind decodeMemWord = none := by
  have hw : 0x9b000000 + (m % 32) * 0x10000 + (a % 32) * 0x400 + (n % 32) * 0x20
      + (d % 32) < 2 ^ 32 := by omega
  rw [encMadd, leWord_wordLE _ hw, Option.bind_some]
  unfold decodeMemWord fldImms fldRd
  repeat rw [ite_eq_right (by omega)]

/-- The high-multiply words are outside the memory-and-branch classes. -/
theorem memNone_umulh (d n m : Nat) :
    (leWord (encUmulh d n m)).bind decodeMemWord = none := by
  have hw : 0x9bc00000 + (m % 32) * 0x10000 + 31 * 0x400 + (n % 32) * 0x20
      + (d % 32) < 2 ^ 32 := by omega
  rw [encUmulh, leWord_wordLE _ hw, Option.bind_some]
  unfold decodeMemWord fldImms fldRd
  repeat rw [ite_eq_right (by omega)]

/-- The register number of a register of `armRegs` is not that of XZR. -/
theorem xNum_armRegs_ne {r : String} (h : r ∈ armRegs) : xNum (gpOf armAlloc r) % 32 ≠ 31 := by
  intro h31
  rw [Nat.mod_eq_of_lt (xNum_lt_32 _)] at h31
  have hx := xRegName_xNum_armRegs h
  rw [h31, gpOf_armAlloc h] at hx
  exact ne_xzr_of_armRegs h hx.symm

/-- A source of the carry chain is fixed by the assignment and by `xRegName ∘ xNum`. -/
theorem armCarrySrc?_alloc {x : LOperand} {a : String} (h : armCarrySrc? x = some a) :
    gpOf armAlloc a = a ∧ xRegName (xNum (gpOf armAlloc a)) = gpOf armAlloc a := by
  rcases armCarrySrc?_inv h with ⟨-, ha⟩ | ⟨-, rfl⟩
  · exact ⟨gpOf_armAlloc ha, xRegName_xNum_armRegs ha⟩
  · exact ⟨rfl, xRegName_xNum "xzr" (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩

/-- **The byte round trip of an operation of the carry chain.** -/
theorem binst_decode (op : ArmCarryOp) {d a b : String} {x y : LOperand} (hd : d ∈ armRegs)
    (ha : armCarrySrc? x = some a) (hb : armCarrySrc? y = some b) :
    decodeBM64 (encodeBMInst armAlloc (.alu (op.binst d a b))) = some (.alu (op.binst d a b)) := by
  have ed := gpOf_armAlloc hd
  have xd := xRegName_xNum_armRegs hd
  have nd := xNum_armRegs_ne hd
  obtain ⟨ea, xa⟩ := armCarrySrc?_alloc ha
  obtain ⟨eb, xb⟩ := armCarrySrc?_alloc hb
  refine roundtrip_bminst_alu armAlloc _ _ ?_ ?_
  · cases op <;> simp only [ArmCarryOp.binst, encodeBInst]
    · exact memNone_addsubX_flags _ _ _ _ nd
    · exact memNone_addSubCarry _ _ _ _ _
    · exact memNone_addSubCarry _ _ _ _ _
    · exact memNone_addsubX_flags _ _ _ _ nd
    · exact memNone_addSubCarry _ _ _ _ _
    · exact memNone_addSubCarry _ _ _ _ _
  · cases op <;> simp only [ArmCarryOp.binst]
    · rw [roundtrip_binst_adds armAlloc d a b xd xa xb, ed, ea, eb]
    · rw [roundtrip_binst_adcs armAlloc d a b xd xa xb, ed, ea, eb]
    · rw [roundtrip_binst_adc armAlloc d a b xd xa xb, ed, ea, eb]
    · rw [roundtrip_binst_subs armAlloc d a b xd xa xb, ed, ea, eb]
    · rw [roundtrip_binst_sbcs armAlloc d a b xd xa xb, ed, ea, eb]
    · rw [roundtrip_binst_sbc armAlloc d a b xd xa xb, ed, ea, eb]

/-- **The byte round trip of a selected instruction of the carry chain and the multiplies.** -/
theorem armSelCarry_decode {arrs : List String} {cells : List (String × Nat)} {i : LinstrRM}
    {bi : BMInst} (h : armSelCarry arrs cells i = some bi) :
    decodeBM64 (encodeBMInst armAlloc bi) = some bi := by
  obtain ⟨d, x, y, a, b, hd, -, -, ⟨op, -, ha, hb, rfl⟩ | ⟨-, ha, hb, rfl⟩ | ⟨-, ha, hb, rfl⟩⟩ :=
    armSelCarry_inv h
  · exact binst_decode op hd ha hb
  · obtain ⟨-, ha⟩ := armMulSrc?_inv ha
    obtain ⟨-, hb⟩ := armMulSrc?_inv hb
    refine roundtrip_bminst_alu armAlloc _ _ (memNone_madd _ _ _ _) ?_
    rw [roundtrip_binst_mul armAlloc d a b (xRegName_xNum_armRegs hd) (xRegName_xNum_armRegs ha)
      (xRegName_xNum_armRegs hb), gpOf_armAlloc hd, gpOf_armAlloc ha, gpOf_armAlloc hb]
  · obtain ⟨-, ha⟩ := armMulSrc?_inv ha
    obtain ⟨-, hb⟩ := armMulSrc?_inv hb
    refine roundtrip_bminst_alu armAlloc _ _ (memNone_umulh _ _ _) ?_
    rw [roundtrip_binst_umulh armAlloc d a b (xRegName_xNum_armRegs hd)
      (xRegName_xNum_armRegs ha) (xRegName_xNum_armRegs hb), gpOf_armAlloc hd,
      gpOf_armAlloc ha, gpOf_armAlloc hb]

/-- **The byte round trip of a selected instruction of `armSelK`.** -/
theorem armSelK_decode {arrs : List String} {sz : String → Nat} {cells : List (String × Nat)}
    {i : LinstrRM} {bi : BMInst} (h : armSelK arrs sz cells i = some bi) :
    decodeBM64 (encodeBMInst armAlloc bi) = some bi := by
  unfold armSelK at h
  split at h
  · rename_i hc
    cases h
    exact armSelCarry_decode hc
  · exact armSelX_decode h

/-- **The block round trip of `armSelK`.** -/
theorem armSelK_decodeBlock {arrs : List String} {sz : String → Nat}
    {cells : List (String × Nat)} :
    ∀ (is : List LinstrRM) (bs : List BMInst), is.mapM (armSelK arrs sz cells) = some bs →
      decodeBMBlock (encodeBMBlock armAlloc bs) = some bs := by
  intro is
  induction is with
  | nil =>
      intro bs h
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h; rfl
  | cons i is ih =>
      intro bs h
      simp only [List.mapM_cons, bind, pure] at h
      obtain ⟨bi, hi, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs', hs, h''⟩ := Option.bind_eq_some_iff.mp h'
      cases h''
      have ih' := ih bs' hs
      simp only [encodeBMBlock, List.flatMap_cons] at ih' ⊢
      rw [decodeBMBlock_append _ _ (encodeBMInst_length armAlloc bi), armSelK_decode hi,
        Option.bind_some, ih']
      rfl

end CatCrypt.Crypto.SecureCompilation.ARMBackend.ArmCarry
