/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.AdxChainFuse
public import CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeCarry
public import CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW

/-!
# Carry-flag agreement of the address machine and the x86 machine

A carry chain held in the machine carry flag starts with `ADD:64 D, [D, S]`, printed
`add S, D`, and continues with `ADCX:64 D, [D, S]`, printed `adcx S, D`. The address machine
steps both on the flag `LstateA.cf`. This file relates that flag to the machine carry flag
across the links of a chain and across the instructions between two links.

The encoder drops the first source of a two-source `ADCX:64`, so its bytes compute the step of
the address machine only when the destination is the first source. The instruction forms
`adcxFI` and `addFI` have one parameter for both.

## Main definitions

* `adcxFI`, `addFI`: the two links of a chain, in two-address form.
* `adcxFPieces`, `adcxFOk`: the byte piece of the flag-reading link and its conditions.
* `CfAt`: the machine carry flag holds the carry flag of the address machine.
* `keepsCf`: the machine instructions that keep the carry flag.

## Main results

* `adcxF_bytes`: the encoding of the flag-reading link is its byte piece, which decodes.
* `adcxF_allDirect`: the machine instruction of the flag-reading link is direct.
* `runBlock_cf_of_keepsCf`, `fstepA_cf_quiet`, `cfAt_of_quiet`: the agreement `CfAt` across the
  instructions between two links.
* `sim_adcxF`: the flag-reading link preserves `ACorrW` and `CfAt`.
* `sim_addF_cf`: the first link establishes `CfAt`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.CarryFlagAgree

open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.AdxChainFuse (adcx_isDirect)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGen
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeCarry
open CatCrypt.Crypto.SecureCompilation.X86Backend.MachineConstantTime (IsDirect)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagNestJoin
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem

/-! ## The links of a chain in the flag -/

/-- `ADCX:64 D, [D, S]`: `D := D + S +` the carry flag. -/
def adcxFI (D S : String) : LinstrR := .Lopn [.reg D] "ADCX:64" [.reg D, .reg S]

/-- `ADD:64 D, [D, S]`, the first link of a chain in the flag. -/
def addFI (D S : String) : LinstrR := .Lopn [.reg D] "ADD:64" [.reg D, .reg S]

/-- The byte piece of the flag-reading link: `adcx S, D`, with no `bt`. -/
def adcxFPieces (D S : String) : List (List (BitVec 8) × JInstr 64) :=
  [(ScalarEncoder.encAdxCarry 0x66 (gpNumU D) (gpNumU S), .adcx (phys D) (.reg (phys S)))]

/-- The conditions of the flag-reading link: general-purpose operands. -/
def adcxFOk (D S : String) : Bool := gpOk D && gpOk S

/-- **The bytes of the flag-reading link.** -/
theorem adcxF_bytes (P : Params) (D S : String) :
    encodeLopn P.frame P.spillW (adcxFI D S) P.qsaveB = (adcxFPieces D S).flatMap Prod.fst
      ∧ ∀ q ∈ adcxFPieces D S, PieceDec q := by
  have hst : stripWidthTag "ADCX:64" = "ADCX" := by decide +kernel
  have hpx : adxPrefix "ADCX" = some 0x66 := rfl
  refine ⟨?_, ?_⟩
  · simp (config := { decide := true }) [adcxFI, adcxFPieces, encodeLopn, hst, hpx]
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact pieceDec_adcx _ _ (gpNumU_lt_16 D) (gpNumU_lt_16 S)

/-- The machine instruction of the flag-reading link is a direct instruction. -/
theorem adcxF_allDirect (D S : String) :
    ∀ j ∈ (adcxFPieces D S).map Prod.snd, IsDirect j := by
  simpa [adcxFPieces] using adcx_isDirect _ _

/-! ## The agreement and the instructions between two links -/

/-- The machine carry flag holds the carry flag of the address machine. -/
def CfAt (sa : AState) (s : LstateA) : Prop := sa.flags.cf = some s.cf

/-- The machine instructions that keep the carry flag: those of `DecodeCarry.keepsFlags`,
    the widening multiplies, the frame store, the carry materialisation and the address
    computation. -/
def keepsCf : JInstr 64 → Bool
  | .mulx _ _ _ _ => true
  | .mulxMem _ _ _ _ _ => true
  | .storeMem _ _ _ => true
  | .setc _ => true
  | .lea _ _ _ _ _ => true
  | j => keepsFlags j

/-- A machine instruction in `keepsCf` keeps the carry flag. -/
theorem evalInstrA_cf_of_keepsCf {j : JInstr 64} (h : keepsCf j = true) (sa : AState) :
    (evalInstrA sa j).flags.cf = sa.flags.cf := by
  cases j <;> first | rfl | simp [keepsCf, keepsFlags] at h

/-- A block of machine instructions in `keepsCf` keeps the carry flag. -/
theorem runBlock_cf_of_keepsCf :
    ∀ (js : List (JInstr 64)) (sa : AState), js.all keepsCf = true →
      (aMachine.runBlock sa js).flags.cf = sa.flags.cf
  | [], _, _ => rfl
  | j :: js, sa, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (runBlock_cf_of_keepsCf js _ h.2).trans (evalInstrA_cf_of_keepsCf h.1 sa)

/-- A register-file step at an instruction that is neither a flag writer nor of the carry
    family keeps the carry flag of the address machine. -/
theorem regStepA_cf_quiet {i : LinstrRM} (ha : aluFlagOp? i = none) (hk : carryArgs? i = none)
    {s s' : LstateA} {zf zf' : Bool} (h : regStepA i s zf = some (s', zf')) : s'.cf = s.cf := by
  unfold regStepA at h
  obtain ⟨⟨b, z⟩, hb, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact (fstepF_flags_quiet ha hk hb).1

/-- A step of the address machine at an instruction that is neither a flag writer nor of
    the carry family keeps the carry flag of the address machine. -/
theorem fstepA_cf_quiet {frame : String → Option (BitVec 64)} {i : LinstrRM}
    (ha : aluFlagOp? i = none) (hk : carryArgs? i = none) {s s' : LstateA} {zf zf' : Bool}
    (h : fstepA frame i s zf = some (s', zf')) : s'.cf = s.cf := by
  have hcmp : ∀ d x n t, regStepA (.Lopn [.reg d] "CMP:64" [.reg x, .imm n], t) s zf
      = some (s', zf') → s'.cf = s.cf := fun d x n t =>
    regStepA_cf_quiet (by simp +decide [aluFlagOp?]) (by simp +decide [carryArgs?])
  unfold fstepA at h
  repeat' split at h
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl)
    | exact regStepA_cf_quiet ha hk h
    | exact hcmp _ _ _ _ h
    | (rcases orElse_some h with h | ⟨-, h⟩
       · exact regStepA_cf_quiet ha hk h
       · exact (bitStepA_some h).2.1)
    | simp at h

/-- The agreement `CfAt` is kept by a step both of whose sides keep their carry flag. -/
theorem cfAt_of_quiet {sa sb : AState} {s s' : LstateA} (hj : sb.flags.cf = sa.flags.cf)
    (hs : s'.cf = s.cf) (h : CfAt sa s) : CfAt sb s' := by
  grind [CfAt]

/-! ## The step simulations with carry-flag agreement -/

/-- The address machine steps `ADCX:64 D, [D, S]` by writing the sum of the words of `D` and
    `S` and the carry flag to `D`, and the carry-out to the carry flag. -/
theorem fstepA_adcxF (frame : String → Option (BitVec 64)) (D S : String) (s : LstateA)
    (zf : Bool) {va vb : BitVec 64} (hD : s.reg.getW D 64 = some va)
    (hS : s.reg.getW S 64 = some vb) :
    fstepA frame (adcxFI D S, .reg none) s zf
      = some ({ s with reg := (s.reg.setReg D (x86_ADCX va vb s.cf).2).nextPc
                       cf := (x86_ADCX va vb s.cf).1.getD false }, zf) := by
  have hk : carryArgs? (adcxFI D S, .reg none) = some (.adcx, D, .reg D, .reg S) :=
    carryArgs?_adcx D D S
  have hn : cmpArgs? (adcxFI D S, .reg none) = none :=
    cmpArgs?_carryI "ADCX" D D S (by decide +kernel)
  refine fstepA_of_reg_some frame (c := none) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp +decide [adcxFI, slotMov?]
  · simp +decide [adcxFI, slotCmp?]
  · simp +decide [adcxFI, cellA?]
  · simp +decide [adcxFI, slotCarry?]
  · simp +decide [adcxFI, slotImm?]
  · simp +decide [adcxFI, slotCmov?]
  · unfold regStepA
    rw [fstepF_of_carryArgs hn rfl hk]
    simp only [carryStep, evalOperandN, hD, hS, Option.map_some]
    rfl

/-- The address machine steps `ADD:64 D, [D, S]` with the carry-out of the sum of the words
    of `D` and `S` in the carry flag. -/
theorem fstepA_addF_cf (frame : String → Option (BitVec 64)) (D S : String) (s : LstateA)
    (zf : Bool) {va vb : BitVec 64} (hD : s.reg.getW D 64 = some va)
    (hS : s.reg.getW S 64 = some vb) :
    ∃ t, fstepA frame (addFI D S, .reg none) s zf = some (t, zf)
      ∧ t.cf = (x86_ADD va vb).cf.getD false := by
  have hi : aluFlagOp? (addFI D S, .reg none) = some (.add, .reg D, .reg S) :=
    aluFlagOp?_addI D D S
  have hs := fstepF_binRegI "ADD:64" "ADD" D D S (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) { reg := s.reg, cf := s.cf, of := s.of } zf va hD rfl
  simp only [hS, Option.bind_some,
    show applyOpnN 64 "ADD" [va, vb] = some (va + vb) from rfl, Option.map_some] at hs
  refine ⟨_, fstepA_of_reg_some frame (c := none) rfl ?_ ?_ ?_ ?_ ?_ ?_
    (congrArg (Option.map _) hs), (withALUFlags_reg2 hi hD hS _).1⟩
  · simp +decide [addFI, slotMov?]
  · simp +decide [addFI, slotCmp?]
  · simp +decide [addFI, cellA?]
  · simp +decide [addFI, slotCarry?]
  · simp +decide [addFI, slotImm?]
  · simp +decide [addFI, slotCmov?]

/-- **The flag-reading carry add.** From `ACorrW` and the agreement `CfAt`, with `D` and
    `S` at width `64`, the address-machine step of `ADCX:64 D, [D, S]` is matched by
    `adcx S, D`: the states end related by `ACorrW`, the zero flag is kept and `CfAt` holds
    of the reached states. -/
theorem sim_adcxF (P : Params) (rsp : BitVec 64) (D S : String) (h : adcxFOk D S = true)
    (sa : AState) (s : LstateA) (zf : Bool) (hc : ACorrW rsp sa s)
    (hwD : (s.reg.lvm D).1 = 64) (hwS : (s.reg.lvm S).1 = 64) (hcf : CfAt sa s)
    (s' : LstateA) (zf' : Bool)
    (hst : fstepA (frameP P rsp) (adcxFI D S, .reg none) s zf = some (s', zf')) :
    ACorrW rsp (aMachine.runBlock sa ((adcxFPieces D S).map Prod.snd)) s' ∧ zf' = zf
      ∧ CfAt (aMachine.runBlock sa ((adcxFPieces D S).map Prod.snd)) s' := by
  simp only [adcxFOk, Bool.and_eq_true] at h
  rw [fstepA_adcxF _ D S s zf (hc.wide h.1 hwD) (hc.wide h.2 hwS)] at hst
  cases hst
  obtain ⟨r, m, c⟩ := evalInstrA_adcx sa (phys D) (phys S)
  have hb : sa.flags.cf.getD false = s.cf := by rw [hcf]; rfl
  rw [hb] at r c
  refine ⟨hc.write h.1 (x86_ADCX (sa.regs (phys D)) (sa.regs (phys S)) s.cf).2
    (fun x => congrFun r x) (fun x hx => ?_) (fun x hx => ?_) (Or.inl ?_), rfl, c⟩
  · exact (hc.mem x hx).trans (congrFun m x).symm
  · simp [LstateN.nextPc, LstateN.setReg, hx]
  · exact (getW_setReg_nextPcN s.reg D D _).trans (ite_eq_left rfl)

/-- **The first link.** After `ADD:64 D, [D, S]` on general-purpose names at width `64`,
    matched by `add S, D`, the agreement `CfAt` holds of the reached states. -/
theorem sim_addF_cf (P : Params) (rsp : BitVec 64) (D S : String) (hD : gpOk D = true)
    (hS : gpOk S = true) (sa : AState) (s : LstateA) (zf : Bool) (hc : ACorrW rsp sa s)
    (hwD : (s.reg.lvm D).1 = 64) (hwS : (s.reg.lvm S).1 = 64) (s' : LstateA) (zf' : Bool)
    (hst : fstepA (frameP P rsp) (addFI D S, .reg none) s zf = some (s', zf')) :
    CfAt (aMachine.runBlock sa [.add (phys D) (.reg (phys S))]) s' := by
  obtain ⟨t, ht, hcf⟩ := fstepA_addF_cf (frameP P rsp) D S s zf (hc.wide hD hwD) (hc.wide hS hwS)
  cases ht.symm.trans hst
  exact congrArg some hcf.symm

end CatCrypt.Crypto.SecureCompilation.X86Backend.CarryFlagAgree
