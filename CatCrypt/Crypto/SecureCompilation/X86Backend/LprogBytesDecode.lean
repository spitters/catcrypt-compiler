/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
import all CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
import all CatCrypt.Crypto.SecureCompilation.X86Backend.SailX86BlockRoundtrip
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
public import CatCrypt.Crypto.SecureCompilation.X86Backend.SailX86BlockRoundtrip

/-!
# A decoder for the `LprogBytes` encoder, and the round trip of the logical loops

`LprogBytes.encodeLprogChecked` produces the objects the `catcrypt-mpn` crate
links. This module decodes the function bytes of such an object back to a
program and proves the round trip for the runtime-length logical loops
`mpn_and_n_loop_owned`, `mpn_xor_n_loop_owned` and `mpn_ior_n_loop_owned`.

## The decoder

`decodeLinstr` decodes one instruction off the front of a byte stream to a
`DInstr`: a `JInstr 64` over the canonical `%rN` names, a conditional branch
with its displacement, or `ret`. It calls `SailX86Decoder.decodeJ1` first and
adds the arms that decoder lacks: `ret`, `jcc rel8`, `jcc rel32`, the reg-reg
compare `39 /r` and the sign-extended-`imm8` group-1 form `83 /digit ib`; the
register-indexed `MOV` with a SIB byte is read by `decodeJ1` itself
(`decodeLinstr_loadIdx8`, `decodeLinstr_storeIdx8`). `decodeLinstr_of_decodeJ1` and
`decodeAt_of_decodeJStream` state the agreement with `decodeJ1` and
`decodeJStream`. `decodeLprog` decodes a whole stream and replaces each branch
displacement by the index of the instruction at the target offset.

## Round trips

Each shape has a theorem `decodeLinstr (enc ++ rest) = some (x, rest)` for every
continuation `rest` (§2, §3). That form is prefix-freeness
(`decodeLinstr_prefix_free`) and makes the stream result compositional: an
`Item` list whose positions each satisfy `ItemOK` decodes to its layout
(`decodeAt_items`), and under `branchOK` to the program it denotes
(`decodeLprog_items`). `branchOK` is the well-formedness of branches: the target
label is defined, an instruction follows the definition, and the displacement
lands on the definition's byte offset. Label definitions need not be unique;
the first one is taken, as `LprogBytes.lookupLabel` does. §4 and §6b connect
item lists to `encodeLcmd`; `decodeLprog_fundef` is the statement for
`encodeLfundefBytes`.

## What the kernel evaluates

`frameSize` and `tagShiftCount` go through `String.isPrefixOf` and
`String.toNat?`, which do not reduce in the kernel. The kernel theorems of §7
take the frame size of the body and the count of the `"SHL:0"` tag as
hypotheses, transport the encoding to the body with `MOV:64` in place of the
count-0 shift (`EncEq`, `encodeFrom_congr`, `labelOffsets_congr`), and evaluate
the closed remainder with `decide +kernel`: the byte equality between the
encoder output and the item list, and `branchOK`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport hiding regName
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.ScalarEncoder
open CatCrypt.Crypto.SecureCompilation.X86Backend.SailX86Decoder
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter

/-! ## 1. The decoded instruction and the one-instruction decoder -/

/-- A decoded instruction: a straight-line `JInstr 64` over the canonical `%rN`
    names, a conditional branch carrying its SDM condition nibble and the signed
    displacement from the end of the branch, `ret`, `pushq`/`popq` of a
    register, or a near `call` carrying its signed displacement from the end of
    the call. -/
inductive DInstr where
  | op (i : JInstr 64)
  | jcc (cc : Nat) (disp : Int)
  | ret
  | push (r : String)
  | pop (r : String)
  | call (disp : Int)

/-- `PUSH r64` (`50+r`) and `POP r64` (`58+r`) of the register numbered `n`, the opcode
    byte `op` selecting which; `%rsp` (`n = 4`) is rejected. -/
def decodePushPop (n op : Nat) (rest : List (BitVec 8)) :
    Option (DInstr × List (BitVec 8)) :=
  if n = 4 then none
  else if 0x50 ≤ op ∧ op ≤ 0x57 then some (.push (regName n), rest)
  else if 0x58 ≤ op ∧ op ≤ 0x5f then some (.pop (regName n), rest)
  else none

/-- `PUSH`/`POP` of `r8`–`r15` behind the `REX.B` prefix `41`. -/
def decodeRexPushPop (r : BitVec 8) : List (BitVec 8) → Option (DInstr × List (BitVec 8))
  | op :: rest => if r.toNat = 0x41 then decodePushPop (8 + op.toNat % 8) op.toNat rest else none
  | [] => none

/-- The BMI2 variable shift a VEX `pp` field selects: `01` `SHLX`, `11` `SHRX`, `10`
    `SARX`. -/
def shiftXOf (pp : Nat) : Option (String → String → String → JInstr 64) :=
  if pp = 1 then some JInstr.shlx else if pp = 3 then some JInstr.shrx
  else if pp = 2 then some JInstr.sarx else none

/-- The register-direct three-operand instructions of the VEX map `0F38` at `W = 1`, `L = 0`,
    after the leading `C4` of the three-byte VEX prefix. `SHLX`/`SHRX`/`SARX r64a, r64, r64b`
    (`VEX.LZ.{66,F2,F3}.0F38.W1 F7 /r`): the destination is `ModRM.reg` extended by `R̄`, the
    shifted value `ModRM.rm` extended by `B̄`, the count the inverted `vvvv`. The BMI1
    and-not `ANDN r64a, r64b, r64` (`VEX.LZ.0F38.W1 F2 /r`, `pp = 00`): the destination is
    `ModRM.reg`, the complemented source the inverted `vvvv`, the other source `ModRM.rm`,
    a register or, at `mod ≠ 11`, the cell `[base + disp]` (`andnMem`). In the map `0F3A`
    (`mm = 00011`), the BMI2 rotate `RORX r64, r64, imm8` (`VEX.LZ.F2.0F3A.W1 F0 /r ib`,
    `vvvv = 1111`): the destination `ModRM.reg`, the source `ModRM.rm`, the count the
    trailing byte. -/
def decodeVex3 : List (BitVec 8) → Option (JInstr 64 × List (BitVec 8))
  | v1 :: v2 :: op :: modrm :: rest =>
      if op.toNat = 0xf7 ∧ v1.toNat &&& 31 = 2 ∧ (v2.toNat >>> 7) &&& 1 = 1
          ∧ (v2.toNat >>> 2) &&& 1 = 0 ∧ modField modrm = 3 then
        let rBit := 1 - ((v1.toNat >>> 7) &&& 1)
        let bBit := 1 - ((v1.toNat >>> 5) &&& 1)
        let cnt := regName (15 - ((v2.toNat >>> 3) &&& 15))
        (shiftXOf (v2.toNat &&& 3)).map fun mk =>
          (mk (regName (rBit * 8 + regField modrm)) (regName (bBit * 8 + rmField modrm)) cnt,
            rest)
      else if op.toNat = 0xf2 ∧ v1.toNat &&& 31 = 2 ∧ (v2.toNat >>> 7) &&& 1 = 1
          ∧ (v2.toNat >>> 2) &&& 1 = 0 ∧ v2.toNat &&& 3 = 0 ∧ modField modrm = 3 then
        let rBit := 1 - ((v1.toNat >>> 7) &&& 1)
        let bBit := 1 - ((v1.toNat >>> 5) &&& 1)
        some (.andn (regName (rBit * 8 + regField modrm)) (regName (15 - ((v2.toNat >>> 3) &&& 15)))
          (regName (bBit * 8 + rmField modrm)), rest)
      else if op.toNat = 0xf0 ∧ v1.toNat &&& 31 = 3 ∧ (v2.toNat >>> 7) &&& 1 = 1
          ∧ (v2.toNat >>> 2) &&& 1 = 0 ∧ v2.toNat &&& 3 = 3
          ∧ (v2.toNat >>> 3) &&& 15 = 15 ∧ modField modrm = 3 then
        let rBit := 1 - ((v1.toNat >>> 7) &&& 1)
        let bBit := 1 - ((v1.toNat >>> 5) &&& 1)
        match rest with
        | ib :: rest1 =>
            some (.rorx (regName (rBit * 8 + regField modrm)) (regName (bBit * 8 + rmField modrm))
              (.imm ib.toNat), rest1)
        | [] => none
      else if op.toNat = 0xf2 ∧ v1.toNat &&& 31 = 2 ∧ (v2.toNat >>> 7) &&& 1 = 1
          ∧ (v2.toNat >>> 2) &&& 1 = 0 ∧ v2.toNat &&& 3 = 0 then
        let rBit := 1 - ((v1.toNat >>> 7) &&& 1)
        let bBit := 1 - ((v1.toNat >>> 5) &&& 1)
        match decodeMemTail 0 (modrm :: rest) with
        | some (rf, bLow, none, off, rest1) =>
            some (.andnMem (regName (rBit * 8 + rf)) (regName (15 - ((v2.toNat >>> 3) &&& 15)))
              (regName (bBit * 8 + bLow)) off, rest1)
        | _ => none
      else none
  | _ => none

/-- The 64-bit value an `imm8` sign-extends to. -/
def signExt8 (b : BitVec 8) : Nat := (b.signExtend 64).toNat

/-- The group-1 `/digit` of the `83 /digit ib` form: `aluImmMnemonic` extended by
    `CMP = /7`. -/
def aluImm8Mnemonic (digit : Nat) : Option (String → JOperand → JInstr 64) :=
  if digit = 7 then some JInstr.cmp else aluImmMnemonic digit

/-- The condition whose `tttn` code (`ScalarEncoder.condCode`) is `n`; `none` above `15`. -/
def condOfCode? : Nat → Option Condt
  | 0x0 => some .o  | 0x1 => some .no  | 0x2 => some .b  | 0x3 => some .nb
  | 0x4 => some .e  | 0x5 => some .ne  | 0x6 => some .be | 0x7 => some .nbe
  | 0x8 => some .s  | 0x9 => some .ns  | 0xa => some .p  | 0xb => some .np
  | 0xc => some .l  | 0xd => some .nl  | 0xe => some .le | 0xf => some .nle
  | _ => none

theorem condOfCode?_condCode (c : Condt) : condOfCode? (ScalarEncoder.condCode c) = some c := by
  cases c <;> rfl

theorem condCode_lt (c : Condt) : ScalarEncoder.condCode c < 16 := by
  cases c <;> decide

/-- The memory-source operation of an `r ← r/m` opcode: `2B` `SUB`, `23` `AND`, `0B` `OR`,
    `33` `XOR`; `none` for every other byte. -/
def memAluOfOp? (op : Nat) : Option MemAluOp :=
  if op = 0x2b then some .sub else if op = 0x23 then some .and_
  else if op = 0x0b then some .or_ else if op = 0x33 then some .xor_ else none

theorem memAluOfOp?_opcode (o : MemAluOp) : memAluOfOp? (memAluOpcode o) = some o := by
  cases o <;> rfl

/-- The `REX.W`-prefixed forms `decodeJ1_6` has no arm for: the sign-extended-`imm8`
    group-1 form `83 /digit ib`, the memory-source compare `3B /r`, the
    conditional move `0F 40+tttn /r` from memory and, for the conditions `decodeRex` does
    not read, from a register, the memory-source and memory-destination `ADD` `03 /r` and
    `01 /r` and the memory-source `SUB`, `AND`, `OR`, `XOR` (`2B`, `23`, `0B`, `33 /r`)
    against `[base + disp]`, and the register-indexed address
    computation `8D /r` against `[base + index*scale + disp]`. The
    arm for the register-indexed `MOV` `8B`/`89` against `[base + index*scale]` at
    `mod = 00`, is a reading `decodeRex` also gives (`decodeMemTail` under
    `REX.X`), so `decodeLinstr` reaches it on no stream. An index field of `100`
    without `REX.X` names no index register and a base field of `101` at
    `mod = 00` names no base register; both are rejected. At `REX.W = 0` every form
    is a 32-bit operation and is rejected. -/
def decodeRexExt (r : BitVec 8) :
    List (BitVec 8) → Option (JInstr 64 × List (BitVec 8))
  | op :: modrm :: rest =>
      let reg := regName (rexR r * 8 + regField modrm)
      if SailX86Decoder.rexW r ≠ 1 then none
      else if modField modrm = 3 then
        let rm := regName (rexB r * 8 + rmField modrm)
        if op.toNat = 0x83 then
          match rest with
          | ib :: rest1 =>
              (aluImm8Mnemonic (regField modrm)).map
                fun mk => (mk rm (.imm (signExt8 ib)), rest1)
          | [] => none
        else if op.toNat = 0x6b then
          match rest with
          | ib :: rest1 => some (.imulri reg rm (signExt8 ib), rest1)
          | [] => none
        else none
      else if op.toNat = 0x0f then
        -- `0F 40+tttn /r`: the byte after `0F` is the opcode, the ModRM follows it.
        if 0x40 ≤ modrm.toNat ∧ modrm.toNat ≤ 0x4f then
          match decodeMemTail (SailX86Decoder.rexX r) rest with
          | some (rf, bLow, none, off, rest1) =>
              (condOfCode? (modrm.toNat - 0x40)).map fun c =>
                (.cmovccMem c (regName (rexR r * 8 + rf)) (regName (rexB r * 8 + bLow)) off,
                  rest1)
          | _ =>
            -- `0F 40+tttn /r` at `mod = 11`: the register-direct conditional move.
            match rest with
            | m :: rest1 =>
                if modField m = 3 then
                  (condOfCode? (modrm.toNat - 0x40)).map fun c =>
                    (.cmovcc c (regName (rexR r * 8 + regField m))
                      (.reg (regName (rexB r * 8 + rmField m))), rest1)
                else none
            | [] => none
        else none
      else if op.toNat = 0x3b then
        match decodeMemTail (SailX86Decoder.rexX r) (modrm :: rest) with
        | some (rf, bLow, none, off, rest1) =>
            some (.cmpMem (regName (rexR r * 8 + rf)) (regName (rexB r * 8 + bLow)) off, rest1)
        | _ => none
      else if op.toNat = 0x03 then
        match decodeMemTail (SailX86Decoder.rexX r) (modrm :: rest) with
        | some (rf, bLow, none, off, rest1) =>
            some (.addMem (regName (rexR r * 8 + rf)) (regName (rexB r * 8 + bLow)) off, rest1)
        | _ => none
      else if op.toNat = 0x01 then
        match decodeMemTail (SailX86Decoder.rexX r) (modrm :: rest) with
        | some (rf, bLow, none, off, rest1) =>
            some (.addToMem (regName (rexB r * 8 + bLow)) off
              (.reg (regName (rexR r * 8 + rf))), rest1)
        | _ => none
      else if op.toNat = 0x8d then
        match decodeMemTail (SailX86Decoder.rexX r) (modrm :: rest) with
        | some (rf, bLow, some (idx, scale), off, rest1) =>
            some (.lea (regName (rexR r * 8 + rf)) (regName (rexB r * 8 + bLow)) (regName idx)
              scale off, rest1)
        | _ => none
      else if (memAluOfOp? op.toNat).isSome then
        match memAluOfOp? op.toNat, decodeMemTail (SailX86Decoder.rexX r) (modrm :: rest) with
        | some o, some (rf, bLow, none, off, rest1) =>
            some (.aluMem o (regName (rexR r * 8 + rf)) (regName (rexB r * 8 + bLow)) off, rest1)
        | _, _ => none
      else if modField modrm = 0 ∧ rmField modrm = 4 then
        match rest with
        | sib :: rest1 =>
            let idx := rexX r * 8 + regField sib
            let base := rexB r * 8 + rmField sib
            let scale := 2 ^ modField sib
            if idx = 4 ∨ rmField sib = 5 then none
            else if op.toNat = 0x8b then
              some (.loadMemIdx reg (regName base) (regName idx) scale, rest1)
            else if op.toNat = 0x89 then
              some (.storeMemIdx (regName base) (regName idx) scale (.reg reg), rest1)
            else none
        | [] => none
      else none
  | _ => none

/-- The register-direct `MOV %r32, %rm32` (`89 /r`) behind a `REX` prefix at
    `REX.W = 0`, read as `movzx rm 32 reg`: the 32-bit write zero-extends the low half
    of the source into the destination. Every other stream is rejected. -/
def decodeRexMov32 (r : BitVec 8) : List (BitVec 8) → Option (DInstr × List (BitVec 8))
  | op :: modrm :: rest =>
      if SailX86Decoder.rexW r = 0 ∧ op.toNat = 0x89 ∧ modField modrm = 3 then
        some (.op (.movzx (regName (rexB r * 8 + rmField modrm)) 32
          (regName (rexR r * 8 + regField modrm))), rest)
      else none
  | _ => none

/-- Decode one instruction off the front of a byte stream. `decodeJ1_6` (`decodeJ1`,
    the shift-by-one forms and the register-direct compares) is tried first, so the
    decoders agree wherever `decodeJ1_6` succeeds; the remaining arms are `ret`
    (`C3`), `jcc rel8` (`70+cc cb`), `jcc rel32` (`0F 80+cc cd`), the `REX`-prefixed
    forms of `decodeRexExt`, `decodeRexPushPop` and `decodeRexMov32`, and the 32-bit
    `MOV $imm32, %r32` without a prefix (`B8+rd id`), which zero-extends into the
    64-bit register and is read as the 64-bit `MOV` of the immediate. -/
def decodeLinstr : List (BitVec 8) → Option (DInstr × List (BitVec 8))
  | [] => none
  | b0 :: rest =>
      match decodeJ1_6 (b0 :: rest) with
      | some (i, r) => some (.op i, r)
      | none =>
        if b0.toNat = 0xc3 then some (.ret, rest)
        else if 0x70 ≤ b0.toNat ∧ b0.toNat ≤ 0x7f then
          match rest with
          | d :: r => some (.jcc (b0.toNat - 0x70) (sdisp8 d), r)
          | [] => none
        else if b0.toNat = 0x0f then
          match rest with
          | o :: d0 :: d1 :: d2 :: d3 :: r =>
              if 0x80 ≤ o.toNat ∧ o.toNat ≤ 0x8f then
                some (.jcc (o.toNat - 0x80) (sdisp32 d0 d1 d2 d3), r)
              else none
          | _ => none
        else if b0.toNat = 0xc4 then
          (decodeVex3 rest).map fun p => (.op p.1, p.2)
        else if isRex b0 then
          (((decodeRexExt b0 rest).map fun p => (.op p.1, p.2)).or
            (decodeRexPushPop b0 rest)).or (decodeRexMov32 b0 rest)
        else if 0x50 ≤ b0.toNat ∧ b0.toNat ≤ 0x5f then
          decodePushPop (b0.toNat % 8) b0.toNat rest
        else if 0xb8 ≤ b0.toNat ∧ b0.toNat ≤ 0xbf then
          match rest with
          | i0 :: i1 :: i2 :: i3 :: r =>
              some (.op (.mov (regName (b0.toNat - 0xb8))
                (.imm (i0.toNat + i1.toNat * 0x100 + i2.toNat * 0x10000
                  + i3.toNat * 0x1000000))), r)
          | _ => none
        else if b0.toNat = 0xe8 then
          match rest with
          | d0 :: d1 :: d2 :: d3 :: r => some (.call (sdisp32 d0 d1 d2 d3), r)
          | _ => none
        else none

/-- `decodeLinstr` extends `decodeJ1_6`: on a stream `decodeJ1_6` decodes, it returns
    the same instruction and the same remaining bytes. -/
theorem decodeLinstr_of_decodeJ1_6 {bs rest : List (BitVec 8)} {i : JInstr 64}
    (h : decodeJ1_6 bs = some (i, rest)) : decodeLinstr bs = some (.op i, rest) := by
  cases bs with
  | nil => simp [decodeJ1_6, decodeJ1, decodeShift1, decodeCmp] at h
  | cons b0 t => simp only [decodeLinstr, h]

/-- `decodeLinstr` extends `decodeJ1`: on a stream `decodeJ1` decodes, it returns the
    same instruction and the same remaining bytes. -/
theorem decodeLinstr_of_decodeJ1 {bs rest : List (BitVec 8)} {i : JInstr 64}
    (h : decodeJ1 bs = some (i, rest)) : decodeLinstr bs = some (.op i, rest) :=
  decodeLinstr_of_decodeJ1_6 (decodeJ1_6_of_decodeJ1 _ _ _ h)

/-! ## 2. Round trips of the shapes `decodeJ1` covers, over register numbers -/

/-- The `REX.B`/`ModRM` split of a register number below 16 recomposes to it. -/
theorem bitsplit (n : Nat) (h : n < 16) : bit n 3 * 8 + (n &&& 7) = n := by
  rw [bit]; exact regsplit_id n h

/-- At `REX.W = 1` the prefix is never elided. -/
theorem rexOpt_w1 (r x b : Nat) : rexOpt 1 r x b = [BitVec.ofNat 8 (rex 1 r x b)] := rfl

/-- A reg-reg legacy ALU/`MOV` form at `REX.W = 1` decodes to the mnemonic
    `aluMnemonic` names, with `rm` the destination and `reg` the source. -/
theorem decodeLinstr_aluRR (op : Nat) (mk : String → JOperand → JInstr 64) (d s : Nat)
    (rest : List (BitVec 8)) (hd : d < 16) (hs : s < 16)
    (hop : aluTableOp op = true) (halu : aluMnemonic op = some mk) :
    decodeLinstr (encAluRRw 1 op d s ++ rest)
      = some (.op (mk (regName d) (.reg (regName s))), rest) := by
  apply decodeLinstr_of_decodeJ1
  simp only [aluTableOp, decide_eq_true_eq] at hop
  obtain ⟨hlt, h0f, hb8, h8b, h89, h81, hc7, h69, hc1, hf7⟩ := hop
  have hm : op % 2 ^ 8 = op := Nat.mod_eq_of_lt hlt
  simp only [encAluRRw, rexOpt_w1,List.cons_append, List.nil_append,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat, hm, ite_eq_right h0f, ite_eq_right hb8, ite_eq_right h8b, ite_eq_right h89,
    modField_modRMReg, regField_modRMReg, rmField_modRMReg,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, bitsplit _ hs, ne_eq,
    not_true_eq_false, ite_false, ite_eq_right h81, ite_eq_right hc7, ite_eq_right h69, ite_eq_right hc1,
    ite_eq_right hf7, halu]

/-- `MOV %s, %d` (`REX.W 89 /r`, register-direct) decodes to `mov d s`. -/
theorem decodeLinstr_movRR (d s : Nat) (rest : List (BitVec 8)) (hd : d < 16) (hs : s < 16) :
    decodeLinstr (encAluRRw 1 0x89 d s ++ rest)
      = some (.op (.mov (regName d) (.reg (regName s))), rest) := by
  apply decodeLinstr_of_decodeJ1
  simp only [encAluRRw, rexOpt_w1, List.cons_append, List.nil_append,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x89 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x89 : Nat) % 2 ^ 8 ∧ (0x89 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0x89 : Nat) % 2 ^ 8 = 0x8b) by decide),
    modField_modRMReg, regField_modRMReg, rmField_modRMReg,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, bitsplit _ hs, ite_true]

/-- `NEG %d` (`REX.W F7 /3`) decodes to `neg d`. -/
theorem decodeLinstr_neg (d : Nat) (rest : List (BitVec 8)) (hd : d < 16) :
    decodeLinstr (ScalarEncoder.encUnaryF7 3 d ++ rest) = some (.op (.neg (regName d)), rest) := by
  apply decodeLinstr_of_decodeJ1
  simp only [ScalarEncoder.encUnaryF7, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append,
    decodeJ1_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0xf7 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0xf7 : Nat) % 2 ^ 8 ∧ (0xf7 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0xf7 : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right (show ¬((0xf7 : Nat) % 2 ^ 8 = 0x89) by decide),
    ite_eq_right (show ¬((0xf7 : Nat) % 2 ^ 8 = 0x81) by decide),
    ite_eq_right (show ¬((0xf7 : Nat) % 2 ^ 8 = 0xc7) by decide),
    ite_eq_right (show ¬((0xf7 : Nat) % 2 ^ 8 = 0x69) by decide),
    ite_eq_right (show ¬((0xf7 : Nat) % 2 ^ 8 = 0xc1) by decide),
    modField_modRMReg, regField_modRMReg, rmField_modRMReg,
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, ne_eq, not_true_eq_false,
    ite_false, ite_true, show (3 : Nat) &&& 7 = 3 by decide]

/-- `encRspMem` is the `[base + disp]` encoder at base `%rsp`. -/
theorem encRspMem_eq_memTail (op r : Nat) (off : Int) :
    encRspMem 1 op r off
      = BitVec.ofNat 8 (rex 1 (bit r 3) 0 0) :: BitVec.ofNat 8 op :: memTail r 4 off := by
  simp only [encRspMem, rexOpt_w1, memTail]
  split_ifs <;> simp_all

/-- `MOV off(%rsp), %r` decodes to a `loadMem` off `%rsp`. -/
theorem decodeLinstr_rspLoad (r : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (h : dispOk32 off = true) :
    decodeLinstr (encRspMem 1 0x8b r off ++ rest)
      = some (.op (.loadMem (regName r) "%rsp" off), rest) := by
  apply decodeLinstr_of_decodeJ1
  simp only [encRspMem_eq_memTail, List.cons_append,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x8b : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x8b : Nat) % 2 ^ 8 ∧ (0x8b : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1),
    decodeMemTail_memTail32 _ _ _ _ h,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    rexB_rex _ _ _ (Nat.zero_le 1), bitsplit _ hr, ite_true]
  rfl

/-- `MOV %r, off(%rsp)` decodes to a `storeMem` off `%rsp`. -/
theorem decodeLinstr_rspStore (r : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (h : dispOk32 off = true) :
    decodeLinstr (encRspMem 1 0x89 r off ++ rest)
      = some (.op (.storeMem "%rsp" off (.reg (regName r))), rest) := by
  apply decodeLinstr_of_decodeJ1
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r 4 off
  have hdec := decodeMemTail_memTail32 r 4 off rest h
  rw [hm, List.cons_append] at hdec
  simp only [encRspMem_eq_memTail, List.cons_append, hm,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x89 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x89 : Nat) % 2 ^ 8 ∧ (0x89 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0x89 : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right hmod, SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1), hdec,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    rexB_rex _ _ _ (Nat.zero_le 1), bitsplit _ hr, ite_true]
  rfl

/-- The frame `leaq disp(%rsp), %rsp` is the `[base + disp]` `LEA` at base and
    destination `%rsp`, for a nonzero displacement. -/
theorem encLeaRspFrame_eq_memTail (disp : Int) (h0 : disp ≠ 0) :
    encLeaRspFrame disp
      = BitVec.ofNat 8 (rex 1 (bit 4 3) 0 (bit 4 3)) :: BitVec.ofNat 8 0x8d
          :: memTail 4 4 disp := by
  simp only [encLeaRspFrame, memTail]
  split_ifs <;> simp_all <;> decide

/-- The frame `leaq disp(%rsp), %rsp` decodes to the index-free `lea` on `%rsp`. -/
theorem decodeLinstr_leaRsp (disp : Int) (rest : List (BitVec 8))
    (h0 : disp ≠ 0) (h : dispOk32 disp = true) :
    decodeLinstr (encLeaRspFrame disp ++ rest)
      = some (.op (.lea "%rsp" "%rsp" "%rsp" 0 disp), rest) := by
  apply decodeLinstr_of_decodeJ1
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head 4 4 disp
  have hdec := decodeMemTail_memTail32 4 4 disp rest h
  rw [hm, List.cons_append] at hdec
  simp only [encLeaRspFrame_eq_memTail disp h0, List.cons_append, hm,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x8d : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x8d : Nat) % 2 ^ 8 ∧ (0x8d : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0x8d : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right (show ¬((0x8d : Nat) % 2 ^ 8 = 0x89) by decide),
    ne_eq, hmod, not_false_eq_true, ite_eq_left,
    SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (bit_le_one _ _), hdec,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _)]
  rfl

/-- `encMemMovw` at base `%rsp` is the `[base + disp]` encoder at base `%rsp`. -/
theorem encMemMovw_rsp_eq_memTail (op r : Nat) (off : Int) :
    encMemMovw 1 op r 4 off
      = BitVec.ofNat 8 (rex 1 (bit r 3) 0 0) :: BitVec.ofNat 8 op :: memTail r 4 off := by
  simp only [encMemMovw, rexOpt_w1, show bit 4 3 = 0 by decide, List.cons_append,
    List.nil_append]

/-- `LEA off(%rsp), %r` (`REX.W 8D /r` at base `%rsp`) decodes to the index-free `lea`
    of `r` from `%rsp`, for every general-purpose `r`. -/
theorem decodeLinstr_leaRspR (r : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (h : dispOk32 off = true) :
    decodeLinstr (encMemMovw 1 0x8d r 4 off ++ rest)
      = some (.op (.lea (regName r) "%rsp" "%rsp" 0 off), rest) := by
  apply decodeLinstr_of_decodeJ1
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r 4 off
  have hdec := decodeMemTail_memTail32 r 4 off rest h
  rw [hm, List.cons_append] at hdec
  simp only [encMemMovw_rsp_eq_memTail, List.cons_append, hm,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x8d : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x8d : Nat) % 2 ^ 8 ∧ (0x8d : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0x8d : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right (show ¬((0x8d : Nat) % 2 ^ 8 = 0x89) by decide),
    ne_eq, hmod, not_false_eq_true, ite_eq_left,
    SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1), hdec,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    rexB_rex _ _ _ (Nat.zero_le 1), bitsplit _ hr]
  rfl

/-- `MOV $imm32, %d` (`REX.W C7 /0 id`) decodes to a `mov` of the immediate, a
    64-bit value that sign-extends from 32 bits. -/
theorem decodeLinstr_movImm (d v : Nat) (rest : List (BitVec 8))
    (hd : d < 16) (hv : v < 2 ^ 64) (hf : fitsImm32S v = true) :
    decodeLinstr (encMovImmw 1 d v ++ rest)
      = some (.op (.mov (regName d) (.imm v)), rest) := by
  apply decodeLinstr_of_decodeJ1
  simp only [encMovImmw, ite_eq_right (show ¬((1 : Nat) = 0) by decide),
    rexOpt_w1, imm32LE, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append,
    decodeJ1_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0xc7 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0xc7 : Nat) % 2 ^ 8 ∧ (0xc7 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0xc7 : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right (show ¬((0xc7 : Nat) % 2 ^ 8 = 0x89) by decide),
    ite_eq_right (show ¬((0xc7 : Nat) % 2 ^ 8 = 0x81) by decide),
    modField_modRMReg, regField_modRMReg, rmField_modRMReg,
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, ne_eq, not_true_eq_false,
    ite_false, ite_true, show (0 : Nat) &&& 7 = 0 by decide,
    imm32S_imm32LE v hv hf]

/-- The `imm32` group-1 form `op $imm32, %d` (`REX.W 81 /digit id`) decodes to the mnemonic
    its digit names in `aluImmMnemonic`, for a 64-bit immediate that sign-extends from
    32 bits. -/
theorem decodeLinstr_aluImm32 (digit : Nat) (mk : String → JOperand → JInstr 64) (d v : Nat)
    (rest : List (BitVec 8)) (hdig : digit < 8) (hd : d < 16) (hv : v < 2 ^ 64)
    (hf : fitsImm32S v = true) (halu : aluImmMnemonic digit = some mk) :
    decodeLinstr (encAluImmw 1 digit d v ++ rest)
      = some (.op (mk (regName d) (.imm v)), rest) := by
  have hd7 : digit &&& 7 = digit := by
    rw [Nat.and_two_pow_sub_one_eq_mod digit 3]; omega
  apply decodeLinstr_of_decodeJ1
  simp only [encAluImmw, rexOpt_w1, imm32LE, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append,
    decodeJ1_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x81 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x81 : Nat) % 2 ^ 8 ∧ (0x81 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0x81 : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right (show ¬((0x81 : Nat) % 2 ^ 8 = 0x89) by decide),
    modField_modRMReg, regField_modRMReg, rmField_modRMReg, hd7,
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, ne_eq, not_true_eq_false,
    ite_false, ite_true, halu, imm32S_imm32LE v hv hf]

/-- The shift-by-`imm8` form `op $k, %d` (`REX.W C1 /ext ib`) at `ext = 4`, `5` or `7`
    decodes to `shl`, `shr` or `sar` by the immediate `k`, for `k` below `256`. -/
theorem decodeLinstr_shiftImm8 (ext d k : Nat) (rest : List (BitVec 8))
    (hext : ext = 4 ∨ ext = 5 ∨ ext = 7) (hd : d < 16) (hk : k < 256) :
    decodeLinstr (encShiftImmw 1 ext d k ++ rest)
      = some (.op ((if ext = 4 then JInstr.shl else if ext = 5 then JInstr.shr
          else JInstr.sar) (regName d) (.imm k)), rest) := by
  have he7 : ext &&& 7 = ext := by
    rw [Nat.and_two_pow_sub_one_eq_mod ext 3]; omega
  have hk8 : (k &&& 0xff) % 2 ^ 8 = k := by
    simp only [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply decodeLinstr_of_decodeJ1
  simp only [encShiftImmw, rexOpt_w1, List.cons_append, List.nil_append,
    decodeJ1_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0xc1 : Nat) % 2 ^ 8 ∧ (0xc1 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x89) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x81) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0xc7) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x69) by decide),
    modField_modRMReg, regField_modRMReg, rmField_modRMReg, he7,
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, ne_eq, not_true_eq_false,
    ite_false, ite_true, hk8]
  rcases hext with rfl | rfl | rfl <;> simp

/-- The rotate of a register by an `imm8` count (`REX.W C1 /1 ib`) decodes to the machine
    rotate. -/
theorem decodeLinstr_rorImm8 (d k : Nat) (rest : List (BitVec 8)) (hd : d < 16) (hk : k < 256) :
    decodeLinstr (encShiftImmw 1 1 d k ++ rest)
      = some (.op (JInstr.ror (regName d) (.imm k)), rest) := by
  have hk8 : (k &&& 0xff) % 2 ^ 8 = k := by
    simp only [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  apply decodeLinstr_of_decodeJ1
  simp only [encShiftImmw, rexOpt_w1, List.cons_append, List.nil_append,
    decodeJ1_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right
      (show ¬(0xb8 ≤ (0xc1 : Nat) % 2 ^ 8 ∧ (0xc1 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x8b) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x89) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x81) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0xc7) by decide),
    ite_eq_right (show ¬((0xc1 : Nat) % 2 ^ 8 = 0x69) by decide),
    modField_modRMReg, regField_modRMReg, rmField_modRMReg, show (1 : Nat) &&& 7 = 1 by decide,
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, ne_eq, not_true_eq_false,
    ite_false, ite_true, hk8]
  simp

/-! ## 3. Round trips of the shapes outside `decodeJ1` -/

/-- On a stream whose first byte is not a `REX` prefix, `decodeJ1_6` is `decodeJ1`:
    the shift-by-one forms and the compares all start with a `REX.W` byte. -/
theorem decodeJ1_6_of_not_rex {b0 : BitVec 8} {rest : List (BitVec 8)}
    (h : isRex b0 = false) : decodeJ1_6 (b0 :: rest) = decodeJ1 (b0 :: rest) := by
  unfold decodeJ1_6
  cases decodeJ1 (b0 :: rest) with
  | some p => rfl
  | none =>
    rcases rest with _ | ⟨a, _ | ⟨c, t⟩⟩ <;> simp [decodeShift1, decodeCmp, h]

/-- A `REX.W` stream `decodeJ1_6` rejects is routed to `decodeRexExt`. -/
theorem decodeLinstr_rex_of_none (r x b : Nat) (hr : r ≤ 1) (hx : x ≤ 1) (hb : b ≤ 1)
    (rest : List (BitVec 8))
    (hnone : decodeRex (BitVec.ofNat 8 (rex 1 r x b)) rest = none)
    (hs : decodeShift1 (BitVec.ofNat 8 (rex 1 r x b) :: rest) = none)
    (hc : decodeCmp (BitVec.ofNat 8 (rex 1 r x b) :: rest) = none) :
    decodeLinstr (BitVec.ofNat 8 (rex 1 r x b) :: rest)
      = (decodeRexExt (BitVec.ofNat 8 (rex 1 r x b)) rest).map fun p => (.op p.1, p.2) := by
  have hc3 : ¬ ((BitVec.ofNat 8 (rex 1 r x b)).toNat = 0xc3) := by
    rw [BitVec.toNat_ofNat]; unfold rex; omega
  have h7 : ¬ (0x70 ≤ (BitVec.ofNat 8 (rex 1 r x b)).toNat
      ∧ (BitVec.ofNat 8 (rex 1 r x b)).toNat ≤ 0x7f) := by
    rw [BitVec.toNat_ofNat]; unfold rex; omega
  have h0f : ¬ ((BitVec.ofNat 8 (rex 1 r x b)).toNat = 0x0f) := by
    rw [BitVec.toNat_ofNat]; unfold rex; omega
  have h6 : decodeJ1_6 (BitVec.ofNat 8 (rex 1 r x b) :: rest) = none := by
    rw [decodeJ1_6_of_none _ (by rw [decodeJ1_rex _ _ _ hr hx hb]; exact hnone), hs, hc]
    rfl
  have hpp : decodeRexPushPop (BitVec.ofNat 8 (rex 1 r x b)) rest = none := by
    have h41 : ¬ ((BitVec.ofNat 8 (rex 1 r x b)).toNat = 0x41) := by
      rw [BitVec.toNat_ofNat]; unfold rex; omega
    cases rest with
    | nil => rfl
    | cons o t => simp only [decodeRexPushPop, ite_eq_right h41]
  have hc4 : ¬ ((BitVec.ofNat 8 (rex 1 r x b)).toNat = 0xc4) := by
    rw [BitVec.toNat_ofNat]; unfold rex; omega
  have hm : decodeRexMov32 (BitVec.ofNat 8 (rex 1 r x b)) rest = none := by
    rcases rest with _ | ⟨o, _ | ⟨m, t⟩⟩ <;>
      simp [decodeRexMov32, rexW_rex _ _ _ hr hx hb]
  simp only [decodeLinstr, h6, ite_eq_right hc3, ite_eq_right h7,
    ite_eq_right h0f, ite_eq_right hc4, isRex_rex _ _ _ hr hx hb, ite_true, hpp, hm, Option.or_none]

/-- `CMP off(%rsp), %r` (`REX.W 3B /r` with a memory operand) decodes to a `cmpMem`
    off `%rsp`. -/
theorem decodeLinstr_rspCmp (r : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (h : dispOk32 off = true) :
    decodeLinstr (encRspMem 1 0x3b r off ++ rest)
      = some (.op (.cmpMem (regName r) "%rsp" off), rest) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r 4 off
  have hdec := decodeMemTail_memTail32 r 4 off rest h
  rw [hm, List.cons_append] at hdec
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit r 3) 0 0))
      (BitVec.ofNat 8 0x3b :: m :: (ts ++ rest)) = none := by
    simp [decodeRex, hmod]
  have hs : decodeShift1 (BitVec.ofNat 8 (rex 1 (bit r 3) 0 0) :: BitVec.ofNat 8 0x3b
      :: m :: (ts ++ rest)) = none := by
    simp [decodeShift1]
  have hc : decodeCmp (BitVec.ofNat 8 (rex 1 (bit r 3) 0 0) :: BitVec.ofNat 8 0x3b
      :: m :: (ts ++ rest)) = none := by
    simp [decodeCmp, hmod]
  simp only [encRspMem_eq_memTail, hm, List.cons_append,
    decodeLinstr_rex_of_none _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1) _ hnone
      hs hc,
    decodeRexExt, BitVec.toNat_ofNat, ite_eq_right hmod,
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1), ne_eq,
    not_true_eq_false, ite_false,
    SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1), hdec,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    rexB_rex _ _ _ (Nat.zero_le 1), bitsplit _ hr]
  rfl

/-- The opcode byte of a conditional move is no register-direct ModRM. -/
theorem modField_cmovOp (c : Condt) :
    modField (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)) ≠ 3 := by
  cases c <;> decide

/-- `CMOVcc off(%rsp), %r` (`REX.W 0F 40+tttn /r` with a memory operand) decodes to a
    `cmovccMem` off `%rsp`. -/
theorem decodeLinstr_rspCmov (c : Condt) (r : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (h : dispOk32 off = true) :
    decodeLinstr (encCmovRspMem 1 (0x40 + ScalarEncoder.condCode c) r off ++ rest)
      = some (.op (.cmovccMem c (regName r) "%rsp" off), rest) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r 4 off
  have hdec := decodeMemTail_memTail32 r 4 off rest h
  rw [hm, List.cons_append] at hdec
  have hop := modField_cmovOp c
  have hlt := condCode_lt c
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit r 3) 0 0))
      (BitVec.ofNat 8 0x0f :: BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)
        :: m :: (ts ++ rest)) = none := by
    simp [decodeRex, hmod]
  have hs : decodeShift1 (BitVec.ofNat 8 (rex 1 (bit r 3) 0 0) :: BitVec.ofNat 8 0x0f
      :: BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c) :: m :: (ts ++ rest)) = none := by
    simp [decodeShift1]
  have hc : decodeCmp (BitVec.ofNat 8 (rex 1 (bit r 3) 0 0) :: BitVec.ofNat 8 0x0f
      :: BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c) :: m :: (ts ++ rest)) = none := by
    simp [decodeCmp, hop]
  have hcc : (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)).toNat - 0x40
      = ScalarEncoder.condCode c := by
    rw [BitVec.toNat_ofNat]; omega
  have hb : 0x40 ≤ (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)).toNat
      ∧ (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)).toNat ≤ 0x4f := by
    rw [BitVec.toNat_ofNat]; omega
  have henc : encCmovRspMem 1 (0x40 + ScalarEncoder.condCode c) r off ++ rest
      = BitVec.ofNat 8 (rex 1 (bit r 3) 0 0) :: BitVec.ofNat 8 0x0f
        :: BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c) :: m :: (ts ++ rest) := by
    rw [encCmovRspMem, rexOpt_w1, hm]; rfl
  rw [henc, decodeLinstr_rex_of_none _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1) _
    hnone hs hc]
  simp only [decodeRexExt, ite_eq_right hop,
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1), ne_eq,
    not_true_eq_false, ite_false, ite_eq_left hb, hcc, condOfCode?_condCode,
    SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1), hdec,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (Nat.zero_le 1),
    rexB_rex _ _ _ (Nat.zero_le 1), bitsplit _ hr]
  rfl

/-- The memory-operand `ADD` forms at `[base + disp]` behind `REX.W`: the stream
    `REX.W op ModRM …` for an opcode byte `op` that `decodeRex` reads only at `mod = 11`
    is routed to `decodeRexExt`. -/
theorem decodeLinstr_memAlu (op r b : Nat) (off : Int) (rest : List (BitVec 8))
    (hop : op = 0x03 ∨ op = 0x01) :
    decodeLinstr (encMemMovw 1 op r b off ++ rest)
      = (decodeRexExt (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3)))
          (BitVec.ofNat 8 op :: (memTail r b off ++ rest))).map fun p => (.op p.1, p.2) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r b off
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3)))
      (BitVec.ofNat 8 op :: m :: (ts ++ rest)) = none := by
    rcases hop with rfl | rfl <;> simp [decodeRex, hmod]
  have hs : decodeShift1 (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3)) :: BitVec.ofNat 8 op
      :: m :: (ts ++ rest)) = none := by
    rcases hop with rfl | rfl <;> simp [decodeShift1]
  have hc : decodeCmp (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3)) :: BitVec.ofNat 8 op
      :: m :: (ts ++ rest)) = none := by
    simp [decodeCmp, hmod]
  simp only [encMemMovw, rexOpt_w1, hm, List.cons_append, List.nil_append]
  rw [decodeLinstr_rex_of_none _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _) _ hnone
    hs hc]

/-- `ADD off(%b), %r` (`REX.W 03 /r` with a memory operand) decodes to `addMem`. -/
theorem decodeLinstr_addMem (r b : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (hb : b < 16) (h : dispOk32 off = true) :
    decodeLinstr (encMemMovw 1 0x03 r b off ++ rest)
      = some (.op (.addMem (regName r) (regName b) off), rest) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r b off
  have hdec := decodeMemTail_memTail32 r b off rest h
  rw [decodeLinstr_memAlu _ _ _ _ _ (Or.inl rfl)]
  rw [hm, List.cons_append] at hdec ⊢
  simp only [decodeRexExt, BitVec.toNat_ofNat, ite_eq_right hmod,
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _), ne_eq,
    not_true_eq_false, ite_false,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _)]
  simp only [SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (bit_le_one _ _), hdec, Nat.reducePow,
    Nat.reduceMod, reduceIte, Nat.reduceEqDiff, ite_true, Option.map_some,
    bitsplit _ hr, bitsplit _ hb]

/-- `ADD %r, off(%b)` (`REX.W 01 /r` with a memory operand) decodes to `addToMem`. -/
theorem decodeLinstr_addToMem (r b : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (hb : b < 16) (h : dispOk32 off = true) :
    decodeLinstr (encMemMovw 1 0x01 r b off ++ rest)
      = some (.op (.addToMem (regName b) off (.reg (regName r))), rest) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r b off
  have hdec := decodeMemTail_memTail32 r b off rest h
  rw [decodeLinstr_memAlu _ _ _ _ _ (Or.inr rfl)]
  rw [hm, List.cons_append] at hdec ⊢
  simp only [decodeRexExt, BitVec.toNat_ofNat, ite_eq_right hmod,
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _), ne_eq,
    not_true_eq_false, ite_false,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _)]
  simp only [SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (bit_le_one _ _), hdec, Nat.reducePow,
    Nat.reduceMod, reduceIte, Nat.reduceEqDiff, ite_true, Option.map_some,
    bitsplit _ hr, bitsplit _ hb]

/-- The memory-source `SUB`, `AND`, `OR` and `XOR` forms at `[base + disp]` behind `REX.W`
    are routed to `decodeRexExt`. -/
theorem decodeLinstr_memAluSrc (o : MemAluOp) (r b : Nat) (off : Int) (rest : List (BitVec 8)) :
    decodeLinstr (encMemMovw 1 (memAluOpcode o) r b off ++ rest)
      = (decodeRexExt (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3)))
          (BitVec.ofNat 8 (memAluOpcode o) :: (memTail r b off ++ rest))).map
          fun p => (.op p.1, p.2) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r b off
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3)))
      (BitVec.ofNat 8 (memAluOpcode o) :: m :: (ts ++ rest)) = none := by
    cases o <;> simp [decodeRex, hmod, memAluOpcode]
  have hs : decodeShift1 (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3))
      :: BitVec.ofNat 8 (memAluOpcode o) :: m :: (ts ++ rest)) = none := by
    cases o <;> simp [decodeShift1, memAluOpcode]
  have hc : decodeCmp (BitVec.ofNat 8 (rex 1 (bit r 3) 0 (bit b 3))
      :: BitVec.ofNat 8 (memAluOpcode o) :: m :: (ts ++ rest)) = none := by
    simp [decodeCmp, hmod]
  simp only [encMemMovw, rexOpt_w1, hm, List.cons_append, List.nil_append]
  rw [decodeLinstr_rex_of_none _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _) _ hnone
    hs hc]

/-- `SUB`/`AND`/`OR`/`XOR off(%b), %r` (`REX.W 2B`/`23`/`0B`/`33 /r` with a memory operand)
    decodes to `aluMem`. -/
theorem decodeLinstr_aluMem (o : MemAluOp) (r b : Nat) (off : Int) (rest : List (BitVec 8))
    (hr : r < 16) (hb : b < 16) (h : dispOk32 off = true) :
    decodeLinstr (encMemMovw 1 (memAluOpcode o) r b off ++ rest)
      = some (.op (.aluMem o (regName r) (regName b) off), rest) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head r b off
  have hdec := decodeMemTail_memTail32 r b off rest h
  rw [decodeLinstr_memAluSrc]
  rw [hm, List.cons_append] at hdec ⊢
  have hop : (BitVec.ofNat 8 (memAluOpcode o)).toNat = memAluOpcode o := by
    cases o <;> rfl
  have hn : ¬ (memAluOpcode o = 0x3b ∨ memAluOpcode o = 0x03) := by cases o <;> decide
  have h0f : memAluOpcode o ≠ 0x0f := by cases o <;> decide
  have h3b : memAluOpcode o ≠ 0x3b := by cases o <;> decide
  have h03 : memAluOpcode o ≠ 0x03 := by cases o <;> decide
  have h01 : memAluOpcode o ≠ 0x01 := by cases o <;> decide
  have h8d : memAluOpcode o ≠ 0x8d := by cases o <;> decide
  simp only [decodeRexExt, hop, ite_eq_right hmod,
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _), ne_eq,
    not_true_eq_false, ite_false, h0f, h3b, h03, h01, h8d, memAluOfOp?_opcode, Option.isSome_some,
    ite_true,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _)]
  simp only [SailX86Decoder.rexX_rex _ _ _ (Nat.zero_le 1) (bit_le_one _ _), hdec,
    Option.map_some, bitsplit _ hr, bitsplit _ hb]

/-- The register-direct conditional move `CMOVcc %s, %d` (`REX.W 0F 40+tttn /r`, `mod = 11`)
    for a condition other than `b`, `e` and `ne` (whose forms `decodeRex` reads) decodes to
    `cmovcc`. -/
theorem decodeLinstr_cmovccRR (c : Condt) (d s : Nat) (rest : List (BitVec 8))
    (hd : d < 16) (hs : s < 16)
    (hc : ScalarEncoder.condCode c ≠ 2 ∧ ScalarEncoder.condCode c ≠ 4
      ∧ ScalarEncoder.condCode c ≠ 5) :
    decodeLinstr (enc0FRRw 1 (0x40 + ScalarEncoder.condCode c) d s ++ rest)
      = some (.op (.cmovcc c (regName d) (.reg (regName s))), rest) := by
  have hop := modField_cmovOp c
  have hlt := condCode_lt c
  have hcc : (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)).toNat - 0x40
      = ScalarEncoder.condCode c := by
    rw [BitVec.toNat_ofNat]; omega
  have hb : 0x40 ≤ (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)).toNat
      ∧ (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)).toNat ≤ 0x4f := by
    rw [BitVec.toNat_ofNat]; omega
  have hv : (BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)).toNat
      = 0x40 + ScalarEncoder.condCode c := by
    rw [BitVec.toNat_ofNat]; omega
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit d 3) 0 (bit s 3)))
      (BitVec.ofNat 8 0x0f :: BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)
        :: BitVec.ofNat 8 (modRMReg d s) :: rest) = none := by
    simp only [decodeRex, BitVec.toNat_ofNat, modField_modRMReg, hv]
    obtain ⟨h2, h4, h5⟩ := hc
    simp only [show (0x0f : Nat) % 2 ^ 8 = 0x0f from rfl, ite_true]
    split_ifs <;> first | omega | rfl
  have hs1 : decodeShift1 (BitVec.ofNat 8 (rex 1 (bit d 3) 0 (bit s 3)) :: BitVec.ofNat 8 0x0f
      :: BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)
      :: BitVec.ofNat 8 (modRMReg d s) :: rest) = none := by
    simp [decodeShift1]
  have hc1 : decodeCmp (BitVec.ofNat 8 (rex 1 (bit d 3) 0 (bit s 3)) :: BitVec.ofNat 8 0x0f
      :: BitVec.ofNat 8 (0x40 + ScalarEncoder.condCode c)
      :: BitVec.ofNat 8 (modRMReg d s) :: rest) = none := by
    simp [decodeCmp, hop]
  have hm : decodeMemTail (SailX86Decoder.rexX (BitVec.ofNat 8 (rex 1 (bit d 3) 0 (bit s 3))))
      (BitVec.ofNat 8 (modRMReg d s) :: rest) = none := by
    simp [decodeMemTail, modField_modRMReg]
  simp only [enc0FRRw, rexOpt_w1, List.cons_append, List.nil_append]
  rw [decodeLinstr_rex_of_none _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _) _
    hnone hs1 hc1]
  simp only [decodeRexExt, ite_eq_right hop,
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _), ne_eq,
    not_true_eq_false, ite_false, ite_eq_left hb, hm, modField_modRMReg, regField_modRMReg,
    rmField_modRMReg, ite_true, hcc, condOfCode?_condCode,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, bitsplit _ hs]
  rfl

/-- The reg-reg compare `CMP %s, %d` (`REX.W 39 /r`) decodes to `cmp d s`. -/
theorem decodeLinstr_cmpRR (d s : Nat) (rest : List (BitVec 8)) (hd : d < 16) (hs : s < 16) :
    decodeLinstr (encAluRRw 1 0x39 d s ++ rest)
      = some (.op (.cmp (regName d) (.reg (regName s))), rest) := by
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit s 3) 0 (bit d 3)))
      (BitVec.ofNat 8 0x39 :: BitVec.ofNat 8 (modRMReg s d) :: rest) = none := by
    simp [decodeRex, modField_modRMReg, aluMnemonic]
  apply decodeLinstr_of_decodeJ1_6
  simp only [encAluRRw, rexOpt_w1, List.cons_append, List.nil_append]
  rw [decodeJ1_6_of_none _ (by
    rw [decodeJ1_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _)]; exact hnone)]
  simp only [decodeShift1, decodeCmp,
    isRex_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), BitVec.toNat_ofNat, modField_modRMReg,
    regField_modRMReg, rmField_modRMReg, bitsplit _ hd, bitsplit _ hs, true_and, ite_true]
  simp

/-- Sign-extending the `imm8` byte of a value the short group-1 form admits at
    `REX.W = 1` recovers the value. -/
theorem signExt8_imm8 (v : Nat) (h : fitsImm8S 1 v = true) :
    signExt8 (BitVec.ofNat 8 (v &&& 0xff)) = v := by
  simp only [fitsImm8S, ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [signExt8, BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.msb_eq_decide, decide_eq_true_eq, show (0xff : Nat) = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  rcases h with h | h <;> split <;> omega

/-- The sign-extended-`imm8` group-1 form `op $imm8, %d` (`REX.W 83 /digit ib`)
    decodes to the mnemonic its digit names, with the immediate sign-extended to
    64 bits. -/
theorem decodeLinstr_aluImm8 (digit : Nat) (mk : String → JOperand → JInstr 64) (d v : Nat)
    (rest : List (BitVec 8)) (hdig : digit < 8) (hd : d < 16)
    (hv : fitsImm8S 1 v = true) (halu : aluImm8Mnemonic digit = some mk) :
    decodeLinstr (encAluImm8 1 digit d v ++ rest)
      = some (.op (mk (regName d) (.imm v)), rest) := by
  have hd7 : digit &&& 7 = digit := by
    rw [Nat.and_two_pow_sub_one_eq_mod digit 3]; omega
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 0 0 (bit d 3)))
      (BitVec.ofNat 8 0x83 :: BitVec.ofNat 8 (modRMReg digit d)
        :: BitVec.ofNat 8 (v &&& 0xff) :: rest) = none := by
    simp [decodeRex, modField_modRMReg, aluMnemonic]
  have hs : decodeShift1 (BitVec.ofNat 8 (rex 1 0 0 (bit d 3)) :: BitVec.ofNat 8 0x83
      :: BitVec.ofNat 8 (modRMReg digit d) :: BitVec.ofNat 8 (v &&& 0xff) :: rest) = none := by
    simp [decodeShift1]
  have hc : decodeCmp (BitVec.ofNat 8 (rex 1 0 0 (bit d 3)) :: BitVec.ofNat 8 0x83
      :: BitVec.ofNat 8 (modRMReg digit d) :: BitVec.ofNat 8 (v &&& 0xff) :: rest) = none := by
    simp [decodeCmp]
  simp only [encAluImm8, rexOpt_w1, List.cons_append, List.nil_append,
    decodeLinstr_rex_of_none _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _) _ hnone
      hs hc,
    decodeRexExt, modField_modRMReg, regField_modRMReg, rmField_modRMReg,
    BitVec.toNat_ofNat, hd7, halu,
    rexW_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _), ne_eq,
    not_true_eq_false, ite_false,
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, ite_true, signExt8_imm8 v hv]
  rfl

/-- The sign-extended-`imm8` multiply `imul $imm8, %d, %d` (`REX.W 6B /r ib`,
    `encImulImm8w`) decodes to `imulri d d v`. -/
theorem decodeLinstr_imulImm8 (d v : Nat) (rest : List (BitVec 8)) (hd : d < 16)
    (hv : fitsImm8S 1 v = true) :
    decodeLinstr (encImulImm8w 1 d v ++ rest)
      = some (.op (.imulri (regName d) (regName d) v), rest) := by
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit d 3) 0 (bit d 3)))
      (BitVec.ofNat 8 0x6b :: BitVec.ofNat 8 (modRMReg d d)
        :: BitVec.ofNat 8 (v &&& 0xff) :: rest) = none := by
    simp [decodeRex, modField_modRMReg, aluMnemonic]
  have hs : decodeShift1 (BitVec.ofNat 8 (rex 1 (bit d 3) 0 (bit d 3)) :: BitVec.ofNat 8 0x6b
      :: BitVec.ofNat 8 (modRMReg d d) :: BitVec.ofNat 8 (v &&& 0xff) :: rest) = none := by
    simp [decodeShift1]
  have hc : decodeCmp (BitVec.ofNat 8 (rex 1 (bit d 3) 0 (bit d 3)) :: BitVec.ofNat 8 0x6b
      :: BitVec.ofNat 8 (modRMReg d d) :: BitVec.ofNat 8 (v &&& 0xff) :: rest) = none := by
    simp [decodeCmp]
  simp only [encImulImm8w, rexOpt_w1, List.cons_append, List.nil_append,
    decodeLinstr_rex_of_none _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _) _ hnone
      hs hc,
    decodeRexExt, modField_modRMReg, regField_modRMReg, rmField_modRMReg,
    BitVec.toNat_ofNat,
    rexW_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _), ne_eq,
    not_true_eq_false, ite_false,
    rexR_rex _ _ _ (bit_le_one _ _) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hd, ite_true, signExt8_imm8 v hv]
  rfl

/-- The shift-by-one form `op $1, %d` (`REX.W D1 /ext`) at `ext = 4`, `5` or `7`
    decodes to `shl`, `shr` or `sar` by the immediate `1`. -/
theorem decodeLinstr_shift1 (ext d : Nat) (rest : List (BitVec 8))
    (hext : ext = 4 ∨ ext = 5 ∨ ext = 7) (hd : d < 16) :
    decodeLinstr (encShift1 1 ext d ++ rest)
      = some (.op ((if ext = 4 then JInstr.shl else if ext = 5 then JInstr.shr
          else JInstr.sar) (regName d) (.imm 1)), rest) := by
  have he7 : ext &&& 7 = ext := by
    rw [Nat.and_two_pow_sub_one_eq_mod ext 3]; omega
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 0 0 (bit d 3)))
      (BitVec.ofNat 8 0xd1 :: BitVec.ofNat 8 (modRMReg ext d) :: rest) = none := by
    simp [decodeRex, modField_modRMReg, aluMnemonic]
  apply decodeLinstr_of_decodeJ1_6
  simp only [encShift1, rexOpt_w1, List.cons_append, List.nil_append]
  rw [decodeJ1_6_of_none _ (by
    rw [decodeJ1_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _)]; exact hnone)]
  simp only [decodeShift1,
    isRex_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    rexW_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), BitVec.toNat_ofNat, modField_modRMReg,
    regField_modRMReg, rmField_modRMReg, he7, bitsplit _ hd, true_and]
  rcases hext with rfl | rfl | rfl <;> simp

/-- The rotate of a register by one (`REX.W D1 /1`) decodes to the machine rotate by `1`. -/
theorem decodeLinstr_ror1 (d : Nat) (rest : List (BitVec 8)) (hd : d < 16) :
    decodeLinstr (encShift1 1 1 d ++ rest)
      = some (.op (JInstr.ror (regName d) (.imm 1)), rest) := by
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 0 0 (bit d 3)))
      (BitVec.ofNat 8 0xd1 :: BitVec.ofNat 8 (modRMReg 1 d) :: rest) = none := by
    simp [decodeRex, modField_modRMReg, aluMnemonic]
  apply decodeLinstr_of_decodeJ1_6
  simp only [encShift1, rexOpt_w1, List.cons_append, List.nil_append]
  rw [decodeJ1_6_of_none _ (by
    rw [decodeJ1_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _)]; exact hnone)]
  simp only [decodeShift1,
    isRex_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    rexW_rex _ _ _ (Nat.zero_le 1) (Nat.zero_le 1) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), BitVec.toNat_ofNat, modField_modRMReg,
    regField_modRMReg, rmField_modRMReg, show (1 : Nat) &&& 7 = 1 by decide, bitsplit _ hd,
    true_and]
  simp

/-- The 32-bit `MOV $imm32, %r32` without a prefix (`B8+rd id`), for a destination
    below `r8` and a value below `2 ^ 32`, decodes to the 64-bit `MOV` of the value:
    the 32-bit write zero-extends into the 64-bit register. -/
theorem decodeLinstr_movImm32 (d v : Nat) (rest : List (BitVec 8)) (hd : d < 8)
    (hv : v < 2 ^ 32) :
    decodeLinstr (encMovImmw 0 d v ++ rest) = some (.op (.mov (regName d) (.imm v)), rest) := by
  have hb : bit d 3 = 0 := by
    simp only [bit, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  have hop : (BitVec.ofNat 8 (0xb8 + d % 8)).toNat = 0xb8 + d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]; omega
  simp only [encMovImmw, ite_true, hb, rexOpt, and_self, List.nil_append, imm32LE,
    List.map_cons, List.map_nil, List.cons_append]
  have hj : decodeJ1 (BitVec.ofNat 8 (0xb8 + d % 8) :: BitVec.ofNat 8 (v &&& 0xff)
      :: BitVec.ofNat 8 ((v >>> 8) &&& 0xff) :: BitVec.ofNat 8 ((v >>> 16) &&& 0xff)
      :: BitVec.ofNat 8 ((v >>> 24) &&& 0xff) :: rest) = none := by
    simp only [decodeJ1, isRex, hop]
    have e1 : ¬ (0xb8 + d = 0x66) := by omega
    have e2 : ¬ (0xb8 + d = 0xf3) := by omega
    have e3 : ¬ (0xb8 + d = 0xc4) := by omega
    have e4 : ¬ (0x40 ≤ 0xb8 + d ∧ 0xb8 + d ≤ 0x4f) := by omega
    have e5 : ¬ (0xb8 + d = 0x0f) := by omega
    simp [e1, e2, e3, e4, e5]
  have hnr : isRex (BitVec.ofNat 8 (0xb8 + d % 8)) = false := by
    simp only [isRex, hop]; simp only [decide_eq_false_iff_not]; omega
  simp only [decodeLinstr, decodeJ1_6_of_not_rex hnr, hj, hop, isRex]
  have f1 : ¬ (0xb8 + d = 0xc3) := by omega
  have f2 : ¬ (0x70 ≤ 0xb8 + d ∧ 0xb8 + d ≤ 0x7f) := by omega
  have f3 : ¬ (0xb8 + d = 0x0f) := by omega
  have f4 : ¬ (0x40 ≤ 0xb8 + d ∧ 0xb8 + d ≤ 0x4f) := by omega
  have f5 : (0xb8 ≤ 0xb8 + d ∧ 0xb8 + d ≤ 0xbf) := by omega
  have f6 : ¬ (0x50 ≤ 0xb8 + d ∧ 0xb8 + d ≤ 0x5f) := by omega
  have f7 : ¬ 0xb8 + d = 0xc4 := by omega
  simp only [f1, f2, f3, f4, f5, f6, f7, ite_false, imm32LE_recompose v hv, Nat.add_sub_cancel_left,
    decide_false, Bool.false_eq_true, and_self, ite_true]

/-- `REX.X` of a `REX.W` prefix. -/
theorem rexX_rex (r x b : Nat) (hr : r ≤ 1) (hx : x ≤ 1) (hb : b ≤ 1) :
    rexX (BitVec.ofNat 8 (rex 1 r x b)) = x := by
  interval_cases r <;> interval_cases x <;> interval_cases b <;> rfl

/-- The scale-8 SIB byte has the layout of a `mod = 11` ModRM byte. -/
theorem sibByte8_eq (idx base : Nat) : sibByte 8 idx base = modRMMem 3 idx base := rfl

/-- The `mod = 00`, `r/m = 100` ModRM byte of a SIB operand. -/
theorem sibModRM_eq (r : Nat) : 0 * 64 + ((r &&& 7) * 8) + 4 = modRMMem 0 r 4 := rfl

/-- The scale-8 SIB byte is not the index-free `%rsp` SIB `0x24`. -/
theorem sibByte8_ne_0x24 (idx base : Nat) : ¬ (modRMMem 3 idx base % 256 = 36) := by
  have hi : idx &&& 7 ≤ 7 := Nat.and_le_right
  have hb : base &&& 7 ≤ 7 := Nat.and_le_right
  unfold modRMMem; omega

/-- The stride-8 register-indexed load `MOV (%base,%idx,8), %r` (`REX.W 8B /r`
    with a SIB byte) decodes to `loadMemIdx`. -/
theorem decodeLinstr_loadIdx8 (r base idx : Nat) (rest : List (BitVec 8))
    (hr : r < 16) (hbase : base < 16) (hidx : idx < 16)
    (hb5 : base &&& 7 ≠ 5) (hi4 : idx ≠ 4) :
    decodeLinstr (encMemMovSibw 1 0x8b r base idx 8 ++ rest)
      = some (.op (.loadMemIdx (regName r) (regName base) (regName idx) 8), rest) := by
  apply decodeLinstr_of_decodeJ1
  have hd := decodeMemTail_sibTail r base idx 8 0 rest hidx hi4 (by decide) (Or.inl ⟨rfl, hb5⟩)
  simp only [ite_eq_right (show ¬((0 : Nat) = 1) by decide), List.cons_append,
    List.nil_append] at hd
  simp only [encMemMovSibw_w1, encMemMovSib, ite_eq_right hb5, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, sibModRM_eq,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (bit_le_one _ _) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x8b : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x8b : Nat) % 2 ^ 8 ∧ (0x8b : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    rexX_rex _ _ _ (bit_le_one _ _) (bit_le_one _ _) (bit_le_one _ _), hd,
    rexR_rex _ _ _ (bit_le_one _ _) (bit_le_one _ _) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hr, bitsplit _ hbase, ite_true]

/-- The stride-8 register-indexed store `MOV %r, (%base,%idx,8)` (`REX.W 89 /r`
    with a SIB byte) decodes to `storeMemIdx`. -/
theorem decodeLinstr_storeIdx8 (r base idx : Nat) (rest : List (BitVec 8))
    (hr : r < 16) (hbase : base < 16) (hidx : idx < 16)
    (hb5 : base &&& 7 ≠ 5) (hi4 : idx ≠ 4) :
    decodeLinstr (encMemMovSibw 1 0x89 r base idx 8 ++ rest)
      = some (.op (.storeMemIdx (regName base) (regName idx) 8 (.reg (regName r))), rest) := by
  apply decodeLinstr_of_decodeJ1
  have hd := decodeMemTail_sibTail r base idx 8 0 rest hidx hi4 (by decide) (Or.inl ⟨rfl, hb5⟩)
  simp only [ite_eq_right (show ¬((0 : Nat) = 1) by decide), List.cons_append,
    List.nil_append] at hd
  simp only [encMemMovSibw_w1, encMemMovSib, ite_eq_right hb5, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, sibModRM_eq,
    decodeJ1_rex _ _ _ (bit_le_one _ _) (bit_le_one _ _) (bit_le_one _ _),
    decodeRex, BitVec.toNat_ofNat,
    ite_eq_right (show ¬((0x89 : Nat) % 2 ^ 8 = 0x0f) by decide),
    ite_eq_right (show ¬(0xb8 ≤ (0x89 : Nat) % 2 ^ 8 ∧ (0x89 : Nat) % 2 ^ 8 ≤ 0xbf) by decide),
    ite_eq_right (show ¬((0x89 : Nat) % 2 ^ 8 = 0x8b) by decide),
    modField_modRMMem _ _ _ (by decide : 0 < 4), ite_eq_right (show ¬((0 : Nat) = 3) by decide),
    rexX_rex _ _ _ (bit_le_one _ _) (bit_le_one _ _) (bit_le_one _ _), hd,
    rexR_rex _ _ _ (bit_le_one _ _) (bit_le_one _ _) (bit_le_one _ _),
    rexB_rex _ _ _ (bit_le_one _ _), bitsplit _ hr, bitsplit _ hbase, ite_true]

/-- The register-indexed address computation `LEA (%base,%idx,scale), %r` (`REX.W 8D /r`
    with a SIB byte) decodes to `lea` with no displacement, for every stride SIB encodes,
    every base register and every index register but `%rsp`. -/
theorem decodeLinstr_leaIdx (r base idx scale : Nat) (rest : List (BitVec 8))
    (hr : r < 16) (hbase : base < 16) (hidx : idx < 16) (hi4 : idx ≠ 4)
    (hs : scaleOk scale = true) :
    decodeLinstr (encMemMovSibw 1 0x8d r base idx scale ++ rest)
      = some (.op (.lea (regName r) (regName base) (regName idx) scale 0), rest) := by
  have hmd : ((if base &&& 7 = 5 then 1 else 0) = 0 ∧ base &&& 7 ≠ 5)
      ∨ (if base &&& 7 = 5 then 1 else 0) = 1 := by
    by_cases h5 : base &&& 7 = 5 <;> simp [h5]
  have hd := decodeMemTail_sibTail r base idx scale _ rest hidx hi4 hs hmd
  have henc : encMemMovSibw 1 0x8d r base idx scale ++ rest
      = BitVec.ofNat 8 (rex 1 (bit r 3) (bit idx 3) (bit base 3)) :: BitVec.ofNat 8 0x8d
        :: (BitVec.ofNat 8 (modRMMem (if base &&& 7 = 5 then 1 else 0) r 4)
          :: BitVec.ofNat 8 (sibByte scale idx base)
          :: (if (if base &&& 7 = 5 then 1 else 0) = 1 then [disp8 0] else []) ++ rest) := by
    by_cases h5 : base &&& 7 = 5 <;> simp [encMemMovSibw_w1, encMemMovSib, h5, modRMMem]
  have hmod : modField (BitVec.ofNat 8 (modRMMem (if base &&& 7 = 5 then 1 else 0) r 4)) ≠ 3 := by
    by_cases h5 : base &&& 7 = 5 <;> simp [h5, modField_modRMMem]
  rw [henc]
  generalize (if base &&& 7 = 5 then 1 else 0) = md at hd hmod ⊢
  generalize BitVec.ofNat 8 (modRMMem md r 4) = m at hd hmod ⊢
  rw [List.cons_append] at hd ⊢
  generalize (BitVec.ofNat 8 (sibByte scale idx base)
    :: (if md = 1 then [disp8 0] else [])) ++ rest = T at hd ⊢
  have hx := rexX_rex (bit r 3) (bit idx 3) (bit base 3) (bit_le_one _ _) (bit_le_one _ _)
    (bit_le_one _ _)
  have hw := rexW_rex (bit r 3) (bit idx 3) (bit base 3) (bit_le_one _ _) (bit_le_one _ _)
    (bit_le_one _ _)
  have hR := rexR_rex (bit r 3) (bit idx 3) (bit base 3) (bit_le_one _ _) (bit_le_one _ _)
    (bit_le_one _ _)
  have hB := rexB_rex (bit r 3) (bit idx 3) (bit base 3) (bit_le_one _ _)
  have hr' := bitsplit _ hr
  have hb' := bitsplit _ hbase
  simp only [bit, Nat.and_one_is_mod] at hx hw hR hB hr' hb' hd
  have hnone : decodeRex (BitVec.ofNat 8 (rex 1 (bit r 3) (bit idx 3) (bit base 3)))
      (BitVec.ofNat 8 0x8d :: m :: T) = none := by
    simp [decodeRex, hmod, hx, hd]
  have hs1 : decodeShift1 (BitVec.ofNat 8 (rex 1 (bit r 3) (bit idx 3) (bit base 3))
      :: BitVec.ofNat 8 0x8d :: m :: T) = none := by
    simp [decodeShift1]
  have hc : decodeCmp (BitVec.ofNat 8 (rex 1 (bit r 3) (bit idx 3) (bit base 3))
      :: BitVec.ofNat 8 0x8d :: m :: T) = none := by
    simp [decodeCmp, hmod]
  rw [decodeLinstr_rex_of_none _ _ _ (bit_le_one _ _) (bit_le_one _ _) (bit_le_one _ _) _
    hnone hs1 hc]
  simp [decodeRexExt, hmod, hw, hx, hd, hR, hB, hr', hb']

/-- The condition nibble a condition-code name encodes to. -/
def ccNibble (cc : String) : Nat := jccOpcode cc - 0x80

theorem ccNibble_le (cc : String) : ccNibble cc ≤ 15 := by
  have := jccOpcode_range cc; unfold ccNibble; omega

/-- `jcc rel8` (`70+cc cb`) decodes to the branch with its condition nibble and
    displacement. -/
theorem decodeLinstr_jcc8 (cc : String) (d : Int) (rest : List (BitVec 8))
    (h : dispOk d = true) :
    decodeLinstr (encJcc8 cc d ++ rest) = some (.jcc (ccNibble cc) d, rest) := by
  have hk := ccNibble_le cc
  have hb : (BitVec.ofNat 8 (0x70 + (jccOpcode cc - 0x80))).toNat = 0x70 + ccNibble cc := by
    rw [BitVec.toNat_ofNat]; unfold ccNibble at *; omega
  have hnr : isRex (BitVec.ofNat 8 (0x70 + (jccOpcode cc - 0x80))) = false := by
    simp only [isRex, hb]; simp only [decide_eq_false_iff_not]; omega
  simp only [encJcc8, List.cons_append, List.nil_append, decodeLinstr,
    decodeJ1_6_of_not_rex hnr, decodeJ1, isRex, hb, sdisp8_disp8 d h]
  have e1 : ¬ (0x70 + ccNibble cc = 0x66) := by omega
  have e2 : ¬ (0x70 + ccNibble cc = 0xf3) := by omega
  have e3 : ¬ (0x70 + ccNibble cc = 0xc4) := by omega
  have e4 : ¬ (0x70 + ccNibble cc = 0xc3) := by omega
  have e5 : (0x70 ≤ 0x70 + ccNibble cc ∧ 0x70 + ccNibble cc ≤ 0x7f) := by omega
  have e6 : ¬ (0x40 ≤ 0x70 + ccNibble cc ∧ 0x70 + ccNibble cc ≤ 0x4f) := by omega
  have e7 : ¬ (0x70 + ccNibble cc = 0x0f) := by omega
  simp [e1, e2, e3, e4, e5, e6, e7]

/-- The `0F` escape followed by five bytes, the second of which is none of the `SETcc`
    opcodes `92`, `94`, `95`, is read as a `jcc rel32`. -/
theorem decodeLinstr_0f (o d0 d1 d2 d3 : BitVec 8) (r : List (BitVec 8))
    (ho : o.toNat ≠ 0x92 ∧ o.toNat ≠ 0x94 ∧ o.toNat ≠ 0x95) :
    decodeLinstr (BitVec.ofNat 8 0x0f :: o :: d0 :: d1 :: d2 :: d3 :: r)
      = if 0x80 ≤ o.toNat ∧ o.toNat ≤ 0x8f then
          some (.jcc (o.toNat - 0x80) (sdisp32 d0 d1 d2 d3), r)
        else none := by
  have h : decodeJ1 (BitVec.ofNat 8 0x0f :: o :: d0 :: d1 :: d2 :: d3 :: r) = none := by
    show decodeSetcBare (o :: d0 :: d1 :: d2 :: d3 :: r) = none
    simp [decodeSetcBare, setccCond?, ho.1, ho.2.1, ho.2.2]
  have h6 : decodeJ1_6 (BitVec.ofNat 8 0x0f :: o :: d0 :: d1 :: d2 :: d3 :: r) = none := by
    rw [decodeJ1_6_of_not_rex (by decide)]; exact h
  simp only [decodeLinstr, h6]
  all_goals rfl

/-- The value a `rel32` field carries for a displacement: its signed 32-bit
    wrap, the displacement itself in range. -/
def wrap32 (d : Int) : Int := (BitVec.ofInt 32 d).toInt

theorem wrap32_of_dispOk32 (d : Int) (h : dispOk32 d = true) : wrap32 d = d := by
  simp only [dispOk32, decide_eq_true_eq] at h
  simp only [wrap32, BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

/-- The four little-endian bytes of a 32-bit value read back as its signed value. -/
theorem sdisp32_imm32LE (v : Nat) (hv : v < 2 ^ 32) :
    sdisp32 (BitVec.ofNat 8 (v &&& 0xff)) (BitVec.ofNat 8 ((v >>> 8) &&& 0xff))
        (BitVec.ofNat 8 ((v >>> 16) &&& 0xff)) (BitVec.ofNat 8 ((v >>> 24) &&& 0xff))
      = (BitVec.ofNat 32 v).toInt := by
  simp only [sdisp32, BitVec.toNat_ofNat, imm32_recompose_mod v hv]

/-- `jcc rel32` (`0F 80+cc cd`) decodes to the branch with its condition nibble
    and the 32-bit wrap of its displacement. -/
theorem decodeLinstr_jcc32_wrap (cc : String) (d : Int) (rest : List (BitVec 8)) :
    decodeLinstr (encJcc32 cc d ++ rest) = some (.jcc (ccNibble cc) (wrap32 d), rest) := by
  have hr := jccOpcode_range cc
  have hb : (BitVec.ofNat 8 (jccOpcode cc)).toNat = jccOpcode cc := by
    rw [BitVec.toNat_ofNat]; omega
  simp only [encJcc32, disp32LE, imm32LE, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  rw [decodeLinstr_0f _ _ _ _ _ _ (by rw [hb]; omega), hb, ite_eq_left hr, sdisp32_imm32LE _ (BitVec.isLt (BitVec.ofInt 32 d)),
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- `jcc rel32` decodes to the branch with its displacement, in range. -/
theorem decodeLinstr_jcc32 (cc : String) (d : Int) (rest : List (BitVec 8))
    (h : dispOk32 d = true) :
    decodeLinstr (encJcc32 cc d ++ rest) = some (.jcc (ccNibble cc) d, rest) := by
  rw [decodeLinstr_jcc32_wrap, wrap32_of_dispOk32 d h]

/-- `call rel32` (`E8 cd`) decodes to the call with the 32-bit wrap of its
    displacement. -/
theorem decodeLinstr_call32_wrap (d : Int) (rest : List (BitVec 8)) :
    decodeLinstr (encCall32 d ++ rest) = some (.call (wrap32 d), rest) := by
  simp only [encCall32, disp32LE, imm32LE, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, decodeLinstr,
    decodeJ1_6_of_not_rex (show isRex (BitVec.ofNat 8 0xe8) = false by decide)]
  rw [show decodeJ1 (BitVec.ofNat 8 0xe8 :: _) = none from rfl]
  simp only [BitVec.toNat_ofNat]
  rw [sdisp32_imm32LE _ (BitVec.isLt (BitVec.ofInt 32 d)), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rfl

/-- `call rel32` decodes to the call with its displacement, in range. -/
theorem decodeLinstr_call32 (d : Int) (rest : List (BitVec 8)) (h : dispOk32 d = true) :
    decodeLinstr (encCall32 d ++ rest) = some (.call d, rest) := by
  rw [decodeLinstr_call32_wrap, wrap32_of_dispOk32 d h]

/-- `ret` (`C3`) decodes to `ret`. -/
theorem decodeLinstr_ret (rest : List (BitVec 8)) :
    decodeLinstr (LeafBytes.encRet ++ rest) = some (.ret, rest) := by
  show decodeLinstr (BitVec.ofNat 8 0xc3 :: rest) = _
  simp only [decodeLinstr, decodeJ1_6_of_not_rex (show isRex (BitVec.ofNat 8 0xc3) = false by decide)]
  rfl

/-- A byte `50`–`5F` without a prefix is read by `decodePushPop`. -/
theorem decodeLinstr_pushPop_bare (b : BitVec 8) (rest : List (BitVec 8))
    (hb : 0x50 ≤ b.toNat ∧ b.toNat ≤ 0x5f) :
    decodeLinstr (b :: rest) = decodePushPop (b.toNat % 8) b.toNat rest := by
  have hnr : isRex b = false := by simp only [isRex, decide_eq_false_iff_not]; omega
  have hj : decodeJ1 (b :: rest) = none := by
    have e1 : ¬ b.toNat = 0x66 := by omega
    have e2 : ¬ b.toNat = 0xf3 := by omega
    have e3 : ¬ b.toNat = 0xc4 := by omega
    have e5 : ¬ b.toNat = 0x0f := by omega
    simp [decodeJ1, e1, e2, e3, hnr, e5]
  have f1 : ¬ b.toNat = 0xc3 := by omega
  have f2 : ¬ (0x70 ≤ b.toNat ∧ b.toNat ≤ 0x7f) := by omega
  have f3 : ¬ b.toNat = 0x0f := by omega
  have f4 : ¬ b.toNat = 0xc4 := by omega
  simp only [decodeLinstr, decodeJ1_6_of_not_rex hnr, hj, ite_eq_right f1, ite_eq_right f2, ite_eq_right f3,
    ite_eq_right f4,
    hnr, ite_eq_left hb, Bool.false_eq_true, ite_false]

/-- The `REX.B` prefix `41` before a byte `50`–`5F` is read by `decodePushPop` at
    `r8`–`r15`. -/
theorem decodeLinstr_pushPop_rex41 (o : BitVec 8) (rest : List (BitVec 8))
    (ho : 0x50 ≤ o.toNat ∧ o.toNat ≤ 0x5f) :
    decodeLinstr (BitVec.ofNat 8 0x41 :: o :: rest)
      = decodePushPop (8 + o.toNat % 8) o.toNat rest := by
  have hr : isRex (BitVec.ofNat 8 0x41) = true := by decide
  have hw : rexW (BitVec.ofNat 8 0x41) = 0 := by decide
  have hj : decodeJ1 (BitVec.ofNat 8 0x41 :: o :: rest) = none := by
    have e0 : ¬ o.toNat = 0x0f := by omega
    have e1 : ¬ (0xb8 ≤ o.toNat ∧ o.toNat ≤ 0xbf) := by omega
    simp [decodeJ1, hr, hw, decodeRexW0, e0, e1]
  have h6 : decodeJ1_6 (BitVec.ofNat 8 0x41 :: o :: rest) = none := by
    rw [decodeJ1_6_of_none _ hj]
    rcases rest with _ | ⟨m, t⟩ <;> simp [decodeShift1, decodeCmp, hw]
  have hx : decodeRexExt (BitVec.ofNat 8 0x41) (o :: rest) = none := by
    rcases rest with _ | ⟨m, t⟩ <;> simp [decodeRexExt, hw]
  have hm : decodeRexMov32 (BitVec.ofNat 8 0x41) (o :: rest) = none := by
    have e : ¬ o.toNat = 0x89 := by omega
    rcases rest with _ | ⟨m, t⟩ <;> simp [decodeRexMov32, e]
  simp only [decodeLinstr, h6, hx, hr, hm, Option.map_none, Option.none_or, Option.or_none,
    decodeRexPushPop]
  rfl

/-- `pushq r` (`50+r`, or `41 50+r` for `r8`–`r15`) decodes to `push r`, for every
    canonical register but `%rsp`. -/
theorem decodeLinstr_push (r : String) (rest : List (BitVec 8)) (hr : r ∈ gpNames)
    (hsp : r ≠ "%rsp") :
    decodeLinstr (LeafBytes.encPushReg r ++ rest) = some (.push r, rest) := by
  simp only [gpNames, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exact absurd rfl hsp
    | (simp only [LeafBytes.encPushReg, gpNum, bit, Nat.reduceShiftRight, Nat.reduceAnd,
        Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, List.map_cons, List.map_nil,
        List.cons_append,
        List.nil_append]
       first
       | (rw [decodeLinstr_pushPop_rex41 _ _ (by decide)]; rfl)
       | (rw [decodeLinstr_pushPop_bare _ _ (by decide)]; rfl))

/-- Bit 7 of a second VEX byte with `W = 1` and a two-bit `pp`. -/
theorem vex2g_w (v pp : Nat) (hpp : pp < 4) :
    (((128 + (15 - (v &&& 15)) * 8 + pp) % 2 ^ 8) >>> 7) &&& 1 = 1 := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_two_pow_sub_one_eq_mod _ 1,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Bit 2 of a second VEX byte with a two-bit `pp` is `L = 0`. -/
theorem vex2g_l (v pp : Nat) (hpp : pp < 4) :
    (((128 + (15 - (v &&& 15)) * 8 + pp) % 2 ^ 8) >>> 2) &&& 1 = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_two_pow_sub_one_eq_mod _ 1,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The low two bits of a second VEX byte are its `pp`. -/
theorem vex2g_pp (v pp : Nat) (hpp : pp < 4) :
    ((128 + (15 - (v &&& 15)) * 8 + pp) % 2 ^ 8) &&& 3 = pp := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_two_pow_sub_one_eq_mod _ 2]
  omega

/-- The inverted `vvvv` field of a second VEX byte recovers the register. -/
theorem vex2g_vvvv (v pp : Nat) (hv : v < 16) (hpp : pp < 4) :
    15 - ((((128 + (15 - (v &&& 15)) * 8 + pp) % 2 ^ 8) >>> 3) &&& 15) = v := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_two_pow_sub_one_eq_mod _ 4,
    Nat.shiftRight_eq_div_pow]
  omega

/-- `SHLX`/`SHRX`/`SARX` (`encShiftX ext dst src cnt`, `VEX.LZ.{66,F2,F3}.0F38.W1 F7 /r`)
    at `ext = 4`, `5` or `7` decodes to `shlx`, `shrx` or `sarx` of `dst`, `src`,
    `cnt`. -/
theorem decodeLinstr_shiftX (ext dst src cnt : Nat) (rest : List (BitVec 8))
    (hext : ext = 4 ∨ ext = 5 ∨ ext = 7) (hd : dst < 16) (hs : src < 16) (hc : cnt < 16) :
    decodeLinstr (encShiftX ext dst src cnt ++ rest)
      = some (.op ((if ext = 4 then JInstr.shlx else if ext = 5 then JInstr.shrx
          else JInstr.sarx) (regName dst) (regName src) (regName cnt)), rest) := by
  have hpp : shiftXpp ext < 4 := by unfold shiftXpp; split_ifs <;> omega
  have hj : decodeJ1 (encShiftX ext dst src cnt ++ rest) = none := by
    simp [encShiftX, encVex3RR, decodeJ1, decodeMulx]
  have hnr : isRex (BitVec.ofNat 8 0xc4) = false := by decide
  simp only [encShiftX, encVex3RR, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append] at hj ⊢
  simp only [decodeLinstr, decodeJ1_6_of_not_rex hnr, hj, BitVec.toNat_ofNat,
    decodeVex3, vex1_map, vex2g_w _ _ hpp, vex2g_l _ _ hpp, vex2g_pp _ _ hpp,
    vex2g_vvvv _ _ hc hpp, vex1_rbar _ _ (bit_le_one _ _) (bit_le_one _ _),
    vex1_bbar _ _ (bit_le_one _ _) (bit_le_one _ _), one_sub_one_sub_bit,
    modField_modRMReg, regField_modRMReg, rmField_modRMReg, bitsplit _ hd, bitsplit _ hs]
  rcases hext with rfl | rfl | rfl <;> simp [shiftXpp, shiftXOf]

/-- The BMI1 and-not `ANDN d, a, b` (`encVex3RR 0b00010 0b00 0xf2 d a b`,
    `VEX.LZ.0F38.W1 F2 /r`, register-direct) decodes to `andn` of `d`, `a`, `b`. -/
theorem decodeLinstr_andn (d a b : Nat) (rest : List (BitVec 8)) (hd : d < 16) (ha : a < 16)
    (hb : b < 16) :
    decodeLinstr (encVex3RR 0b00010 0b00 0xf2 d a b ++ rest)
      = some (.op (.andn (regName d) (regName a) (regName b)), rest) := by
  have hj : decodeJ1 (encVex3RR 0b00010 0b00 0xf2 d a b ++ rest) = none := by
    simp [encVex3RR, decodeJ1, decodeMulx]
  have hnr : isRex (BitVec.ofNat 8 0xc4) = false := by decide
  simp only [encVex3RR, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append] at hj ⊢
  simp only [decodeLinstr, decodeJ1_6_of_not_rex hnr, hj, BitVec.toNat_ofNat,
    decodeVex3, vex1_map, vex2g_w _ _ (show 0 < 4 by decide), vex2g_l _ _ (show 0 < 4 by decide),
    vex2g_pp _ _ (show 0 < 4 by decide), vex2g_vvvv _ _ ha (show 0 < 4 by decide),
    vex1_rbar _ _ (bit_le_one _ _) (bit_le_one _ _),
    vex1_bbar _ _ (bit_le_one _ _) (bit_le_one _ _), one_sub_one_sub_bit,
    modField_modRMReg, regField_modRMReg, rmField_modRMReg, bitsplit _ hd, bitsplit _ hb]
  simp

/-- The BMI1 and-not `ANDN d, a, [b + off]` (`encVex3Mem 0b00010 0b00 0xf2 d a b off`,
    `VEX.LZ.0F38.W1 F2 /r` with a memory operand) decodes to `andnMem` of `d`, `a`, `b`. -/
theorem decodeLinstr_andnMem (d a b : Nat) (off : Int) (rest : List (BitVec 8)) (hd : d < 16)
    (ha : a < 16) (hb : b < 16) (h : dispOk32 off = true) :
    decodeLinstr (encVex3Mem 0b00010 0b00 0xf2 d a b off ++ rest)
      = some (.op (.andnMem (regName d) (regName a) (regName b) off), rest) := by
  obtain ⟨m, ts, hm, hmod⟩ := memTail_head d b off
  have hdec := decodeMemTail_memTail32 d b off rest h
  rw [hm, List.cons_append] at hdec
  have hj : decodeJ1 (encVex3Mem 0b00010 0b00 0xf2 d a b off ++ rest) = none := by
    simp [encVex3Mem, decodeJ1, decodeMulx, hm]
  have hnr : isRex (BitVec.ofNat 8 0xc4) = false := by decide
  have he : encVex3Mem 0b00010 0b00 0xf2 d a b off ++ rest
      = BitVec.ofNat 8 0xc4 :: BitVec.ofNat 8 ((1 - bit d 3) * 128 + 1 * 64 + (1 - bit b 3) * 32
          + 0b00010) :: BitVec.ofNat 8 (128 + (15 - (a &&& 15)) * 8 + 0b00)
          :: BitVec.ofNat 8 0xf2 :: m :: (ts ++ rest) := by
    simp [encVex3Mem, hm]
  rw [he] at hj ⊢
  simp only [decodeLinstr, decodeJ1_6_of_not_rex hnr, hj, BitVec.toNat_ofNat,
    decodeVex3, vex1_map, vex2g_w _ _ (show 0 < 4 by decide), vex2g_l _ _ (show 0 < 4 by decide),
    vex2g_pp _ _ (show 0 < 4 by decide), vex2g_vvvv _ _ ha (show 0 < 4 by decide),
    vex1_rbar _ _ (bit_le_one _ _) (bit_le_one _ _),
    vex1_bbar _ _ (bit_le_one _ _) (bit_le_one _ _), one_sub_one_sub_bit,
    hdec, bitsplit _ hd, bitsplit _ hb]
  simp [hmod]

/-- Bits 0–4 of the first VEX byte of the map `0F3A` are `00011`. -/
theorem vex1_map3 (r b : Nat) :
    (((1 - r) * 128 + 1 * 64 + (1 - b) * 32 + 3) % 2 ^ 8) &&& 31 = 3 := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 5]
  omega

theorem vex1_rbar3 (r b : Nat) (hr : r ≤ 1) (hb : b ≤ 1) :
    ((((1 - r) * 128 + 1 * 64 + (1 - b) * 32 + 3) % 2 ^ 8) >>> 7) &&& 1 = 1 - r := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 1, Nat.shiftRight_eq_div_pow]
  omega

theorem vex1_bbar3 (r b : Nat) (hr : r ≤ 1) (hb : b ≤ 1) :
    ((((1 - r) * 128 + 1 * 64 + (1 - b) * 32 + 3) % 2 ^ 8) >>> 5) &&& 1 = 1 - b := by
  rw [Nat.and_two_pow_sub_one_eq_mod _ 1, Nat.shiftRight_eq_div_pow]
  omega

/-- The BMI2 rotate `RORX d, s, k` (`encRorx d s k`, `VEX.LZ.F2.0F3A.W1 F0 /r ib`) by a
    count `k < 256` decodes to `rorx` of `d`, `s` by the immediate `k`. -/
theorem decodeLinstr_rorx (d s k : Nat) (rest : List (BitVec 8)) (hd : d < 16) (hs : s < 16)
    (hk : k < 256) :
    decodeLinstr (encRorx d s k ++ rest)
      = some (.op (.rorx (regName d) (regName s) (.imm k)), rest) := by
  have hj : decodeJ1 (encRorx d s k ++ rest) = none := by
    simp [encRorx, encVex3RR, decodeJ1, decodeMulx]
  have hnr : isRex (BitVec.ofNat 8 0xc4) = false := by decide
  have hkk : (k &&& 255) % 256 = k := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; omega
  simp only [encRorx, encVex3RR, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append] at hj ⊢
  simp only [decodeLinstr, decodeJ1_6_of_not_rex hnr, hj, BitVec.toNat_ofNat,
    decodeVex3, vex1_map3, vex2g_w _ _ (show 3 < 4 by decide), vex2g_l _ _ (show 3 < 4 by decide),
    vex2g_pp _ _ (show 3 < 4 by decide),
    vex1_rbar3 _ _ (bit_le_one _ _) (bit_le_one _ _),
    vex1_bbar3 _ _ (bit_le_one _ _) (bit_le_one _ _), one_sub_one_sub_bit,
    modField_modRMReg, regField_modRMReg, rmField_modRMReg, bitsplit _ hd, bitsplit _ hs]
  simp [hkk]

/-- `SETE`/`SETNE %d8` (`encSetccReg`, `0F 94`/`95 /0` with the byte-register `REX`)
    decodes to `setcc` of `d`, which writes the low byte and keeps the rest of the
    register. -/
theorem decodeLinstr_setccReg (op d : Nat) (rest : List (BitVec 8))
    (hop : op = 0x94 ∨ op = 0x95) (hd : d < 16) :
    decodeLinstr (encSetccReg op d ++ rest)
      = some (.op (.setcc (if op = 0x94 then .e else .ne) (regName d)), rest) := by
  apply decodeLinstr_of_decodeJ1
  rcases hop with rfl | rfl <;> interval_cases d <;>
    simp [encSetccReg, bit, rex, modRMReg, decodeJ1, decodeSetcBare, decodeRexW0, setccCond?,
      isRex, SailX86Decoder.rexW, modField, regField, rmField, rexB, regName]

/-- `popq r` (`58+r`, or `41 58+r` for `r8`–`r15`) decodes to `pop r`, for every
    canonical register but `%rsp`. -/
theorem decodeLinstr_pop (r : String) (rest : List (BitVec 8)) (hr : r ∈ gpNames)
    (hsp : r ≠ "%rsp") :
    decodeLinstr (LeafBytes.encPopReg r ++ rest) = some (.pop r, rest) := by
  simp only [gpNames, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exact absurd rfl hsp
    | (simp only [LeafBytes.encPopReg, gpNum, bit, Nat.reduceShiftRight, Nat.reduceAnd,
        Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, List.map_cons, List.map_nil,
        List.cons_append,
        List.nil_append]
       first
       | (rw [decodeLinstr_pushPop_rex41 _ _ (by decide)]; rfl)
       | (rw [decodeLinstr_pushPop_bare _ _ (by decide)]; rfl))

/-! ### The register width casts

The byte images of the width-carrying casts carry a `REX` prefix at `REX.W = 0`. -/

/-- The fields of a `REX` prefix at `REX.W = 0` without `REX.X`: it is a `REX` byte with
    `W = 0` whose `R` and `B` bits are the encoded ones, and it is none of the prefix bytes
    `66`, `F3`, `C4`, `C3`, `0F` nor a `jcc rel8` opcode. -/
theorem rex0_fields (r b : Nat) (hr : r ≤ 1) (hb : b ≤ 1) :
    isRex (BitVec.ofNat 8 (rex 0 r 0 b)) = true
      ∧ SailX86Decoder.rexW (BitVec.ofNat 8 (rex 0 r 0 b)) = 0
      ∧ rexR (BitVec.ofNat 8 (rex 0 r 0 b)) = r
      ∧ rexB (BitVec.ofNat 8 (rex 0 r 0 b)) = b
      ∧ 0x40 ≤ (BitVec.ofNat 8 (rex 0 r 0 b)).toNat
      ∧ (BitVec.ofNat 8 (rex 0 r 0 b)).toNat ≤ 0x4f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [isRex, BitVec.toNat_ofNat, rex, decide_eq_true_eq]; omega
  · rw [SailX86Decoder.rexW, Nat.and_two_pow_sub_one_eq_mod _ 1, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    unfold rex; omega
  · rw [rexR, Nat.and_two_pow_sub_one_eq_mod _ 1, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    unfold rex; omega
  · rw [rexB, Nat.and_two_pow_sub_one_eq_mod _ 1, BitVec.toNat_ofNat]
    unfold rex; omega
  · rw [BitVec.toNat_ofNat]; unfold rex; omega
  · rw [BitVec.toNat_ofNat]; unfold rex; omega

/-- `MOVZX %s16, %d32` behind a `REX` prefix at `REX.W = 0` (`REX 0F B7 /r`) decodes to
    `movzx d 16 s`. -/
theorem decodeLinstr_movzx16_bytes (d s : Nat) (rest : List (BitVec 8)) (hd : d < 16)
    (hs : s < 16) :
    decodeLinstr ([BitVec.ofNat 8 (rex 0 (bit d 3) 0 (bit s 3)), BitVec.ofNat 8 0x0f,
        BitVec.ofNat 8 0xb7, BitVec.ofNat 8 (modRMReg d s)] ++ rest)
      = some (.op (.movzx (regName d) 16 (regName s)), rest) := by
  apply decodeLinstr_of_decodeJ1
  obtain ⟨hrex, hw, hR, hB, hlo, hhi⟩ :=
    rex0_fields (bit d 3) (bit s 3) (bit_le_one _ _) (bit_le_one _ _)
  have eD : rexR (BitVec.ofNat 8 (rex 0 (bit d 3) 0 (bit s 3))) * 8
      + regField (BitVec.ofNat 8 (modRMReg d s)) = d := by
    rw [hR, regField_modRMReg]; exact bitsplit _ hd
  have eS : rexB (BitVec.ofNat 8 (rex 0 (bit d 3) 0 (bit s 3))) * 8
      + rmField (BitVec.ofNat 8 (modRMReg d s)) = s := by
    rw [hB, rmField_modRMReg]; exact bitsplit _ hs
  have hm := modField_modRMReg d s
  generalize BitVec.ofNat 8 (rex 0 (bit d 3) 0 (bit s 3)) = r at *
  generalize BitVec.ofNat 8 (modRMReg d s) = mb at *
  have h66 : ¬ r.toNat = 0x66 := by omega
  have hf3 : ¬ r.toNat = 0xf3 := by omega
  have hc4 : ¬ r.toNat = 0xc4 := by omega
  simp [decodeJ1, h66, hf3, hc4, hrex, hw, decodeRexW0, hm, eD, eS]

/-- `MOV %s32, %d32` behind a `REX` prefix at `REX.W = 0` (`REX 89 /r`) decodes to
    `movzx d 32 s`. -/
theorem decodeLinstr_mov32_bytes (d s : Nat) (rest : List (BitVec 8)) (hd : d < 16)
    (hs : s < 16) :
    decodeLinstr ([BitVec.ofNat 8 (rex 0 (bit s 3) 0 (bit d 3)), BitVec.ofNat 8 0x89,
        BitVec.ofNat 8 (modRMReg s d)] ++ rest)
      = some (.op (.movzx (regName d) 32 (regName s)), rest) := by
  obtain ⟨hrex, hw, hR, hB, hlo, hhi⟩ :=
    rex0_fields (bit s 3) (bit d 3) (bit_le_one _ _) (bit_le_one _ _)
  have eD : rexB (BitVec.ofNat 8 (rex 0 (bit s 3) 0 (bit d 3))) * 8
      + rmField (BitVec.ofNat 8 (modRMReg s d)) = d := by
    rw [hB, rmField_modRMReg]; exact bitsplit _ hd
  have eS : rexR (BitVec.ofNat 8 (rex 0 (bit s 3) 0 (bit d 3))) * 8
      + regField (BitVec.ofNat 8 (modRMReg s d)) = s := by
    rw [hR, regField_modRMReg]; exact bitsplit _ hs
  have hm := modField_modRMReg s d
  generalize BitVec.ofNat 8 (rex 0 (bit s 3) 0 (bit d 3)) = r at *
  generalize BitVec.ofNat 8 (modRMReg s d) = mb at *
  have h66 : ¬ r.toNat = 0x66 := by omega
  have hf3 : ¬ r.toNat = 0xf3 := by omega
  have hc4 : ¬ r.toNat = 0xc4 := by omega
  have hc3 : ¬ r.toNat = 0xc3 := by omega
  have h7 : ¬ (0x70 ≤ r.toNat ∧ r.toNat ≤ 0x7f) := by omega
  have h0f : ¬ r.toNat = 0x0f := by omega
  have h41 : decodePushPop (8 + 0x89 % 8) 0x89 (mb :: rest) = none := by
    simp [decodePushPop]
  have hj : decodeJ1 (r :: BitVec.ofNat 8 0x89 :: mb :: rest) = none := by
    simp [decodeJ1, h66, hf3, hc4, hrex, hw, decodeRexW0]
  have h6 : decodeJ1_6 (r :: BitVec.ofNat 8 0x89 :: mb :: rest) = none := by
    rw [decodeJ1_6_of_none _ hj]
    simp [decodeShift1, decodeCmp, hw]
  have hx : decodeRexExt r (BitVec.ofNat 8 0x89 :: mb :: rest) = none := by
    simp [decodeRexExt, hw]
  have hpp : decodeRexPushPop r (BitVec.ofNat 8 0x89 :: mb :: rest) = none := by
    simp [decodeRexPushPop, h41]
  simp [decodeLinstr, h6, hc3, h7, h0f, hc4, hrex, hx, hpp, decodeRexMov32, hw, hm, eD, eS]

/-- `MOVZX %s16, %d32` (`encMovzx16RR`) decodes to `movzx d 16 s`. -/
theorem decodeLinstr_movzx16RR (d s : Nat) (rest : List (BitVec 8)) (hd : d < 16)
    (hs : s < 16) :
    decodeLinstr (encMovzx16RR d s ++ rest)
      = some (.op (.movzx (regName d) 16 (regName s)), rest) :=
  decodeLinstr_movzx16_bytes d s rest hd hs

/-- `MOV %s32, %d32` (`encMov32RR`) decodes to `movzx d 32 s`: the 32-bit write
    zero-extends the low half of `s` into `d`. -/
theorem decodeLinstr_mov32RR (d s : Nat) (rest : List (BitVec 8)) (hd : d < 16)
    (hs : s < 16) :
    decodeLinstr (encMov32RR d s ++ rest)
      = some (.op (.movzx (regName d) 32 (regName s)), rest) :=
  decodeLinstr_mov32_bytes d s rest hd hs

/-- **The decoded width cast.** The zero-extending move `encCastW m d s` of the low `m`
    bits, `m` being `16` or `32`, decodes to `movzx d m s`. -/
theorem decodeLinstr_castW (m d s : Nat) (rest : List (BitVec 8)) (hm : m = 16 ∨ m = 32)
    (hd : d < 16) (hs : s < 16) :
    decodeLinstr (encCastW m d s ++ rest)
      = some (.op (.movzx (regName d) m (regName s)), rest) := by
  rcases hm with rfl | rfl
  · rw [encCastW_16]; exact decodeLinstr_movzx16RR d s rest hd hs
  · rw [encCastW_32]; exact decodeLinstr_mov32RR d s rest hd hs

/-! ## 4. The body encoder as a recursion -/

/-- The parameters `encodeLcmd` fixes for a whole body: frame size, body-uniform
    spill width, qsave block size, and the relaxed label-offset table. -/
structure Params where
  frame : Nat
  spillW : Nat
  qsaveB : Nat
  tbl : List (LLabel × Nat)

/-- The parameters `encodeLcmd` computes from a body. -/
def Params.ofBody (body : Lcmd) : Params :=
  let frame := frameSize body
  let spillW := if bodyIsU64 body then 64 else 32
  let qsaveB := qsaveBytesFor body
  { frame := frame, spillW := spillW, qsaveB := qsaveB,
    tbl := labelOffsets frame spillW body qsaveB }

/-- The byte length `encodeLcmd` assigns the instruction at offset `off`. -/
def Params.lenAt (P : Params) (off : Nat) (i : LinstrR) : Nat :=
  instrLenAt P.frame P.spillW
    (fun l => Int.ofNat (lookupLabel P.tbl l)
      - Int.ofNat (off + instrLenAt P.frame P.spillW (fun _ => 0) i P.qsaveB)) i P.qsaveB

/-- The displacement resolver `encodeLcmd` uses for the instruction at offset
    `off`: label offset minus the end of the instruction. -/
def Params.dispAt (P : Params) (off : Nat) (i : LinstrR) : LLabel → Int :=
  fun l => Int.ofNat (lookupLabel P.tbl l) - Int.ofNat (off + P.lenAt off i)

/-- The bytes of the instruction at offset `off`. -/
def Params.encAt (P : Params) (off : Nat) (i : LinstrR) : List (BitVec 8) :=
  encodeLinstrR P.frame P.spillW (P.dispAt off i) i P.qsaveB
    (isLongForm P.frame P.spillW P.qsaveB i (P.lenAt off i))

/-- `encodeLcmd`'s fold as a recursion from a starting offset. -/
def encodeFrom (P : Params) : Nat → Lcmd → List (BitVec 8)
  | _, [] => []
  | off, instr :: rest =>
      P.encAt off instr.li_i ++ encodeFrom P (off + P.lenAt off instr.li_i) rest

theorem encodeLcmd_fold_eq (P : Params) :
    ∀ (body : Lcmd) (off : Nat) (acc : List (BitVec 8)),
      ((body.foldl (fun (a : Nat × List (BitVec 8)) instr =>
          let (off, bytes) := a
          let i := instr.li_i
          let dispLong : LLabel → Int := fun l =>
            Int.ofNat (lookupLabel P.tbl l)
              - Int.ofNat (off + instrLenAt P.frame P.spillW (fun _ => 0) i P.qsaveB)
          let len := instrLenAt P.frame P.spillW dispLong i P.qsaveB
          let instrEnd := off + len
          let dispOf : LLabel → Int := fun l =>
            Int.ofNat (lookupLabel P.tbl l) - Int.ofNat instrEnd
          (instrEnd, bytes ++ encodeLinstrR P.frame P.spillW dispOf i P.qsaveB
            (isLongForm P.frame P.spillW P.qsaveB i len)))
            (off, acc)).2) = acc ++ encodeFrom P off body := by
  intro body
  induction body with
  | nil => intro off acc; simp [encodeFrom]
  | cons instr rest ih =>
    intro off acc
    rw [List.foldl_cons, ih, encodeFrom, List.append_assoc]
    rfl

/-- `encodeLcmd` is `encodeFrom` at offset `0` under the body's own parameters. -/
theorem encodeLcmd_eq_encodeFrom (body : Lcmd) :
    encodeLcmd body = encodeFrom (Params.ofBody body) 0 body := by
  have h := encodeLcmd_fold_eq (Params.ofBody body) body 0 []
  simpa [encodeLcmd, Params.ofBody] using h

/-! ## 5. Assembled items and the stream decoder

An `Item` is one position of an assembled program: its bytes, the instruction
they decode to (none for a position that carries no bytes), the label the
position defines, and the label a branch at the position targets. Offsets are
prefix sums of the items' byte lengths, so the results of this section do not
depend on how the encoder chose its displacements. -/

/-- One position of an assembled program. -/
structure Item where
  bytes : List (BitVec 8)
  dec : Option DInstr
  label : Option LLabel := none
  target : Option LLabel := none
  /-- The callee symbol of a call without target label; no decoding or well-formedness
      condition reads it. -/
  sym : Option String := none

/-- A position without bytes decodes to nothing; a position with bytes decodes,
    in front of any continuation, to its instruction and that continuation. -/
def ItemOK (it : Item) : Prop :=
  match it.dec with
  | none => it.bytes = []
  | some x => it.bytes ≠ [] ∧ ∀ rest, decodeLinstr (it.bytes ++ rest) = some (x, rest)

/-- A position whose bytes decode to its instruction carries bytes. -/
theorem ItemOK_of_decode {bytes : List (BitVec 8)} {x : DInstr}
    {l t : Option LLabel} {s : Option String}
    (h : ∀ rest, decodeLinstr (bytes ++ rest) = some (x, rest)) :
    ItemOK ⟨bytes, some x, l, t, s⟩ := by
  refine ⟨fun hb => ?_, h⟩
  have h0 := h []
  simp only [show bytes = [] from hb, List.append_nil] at h0
  exact absurd h0 (by simp [decodeLinstr])

/-- The byte stream of an item list. -/
def itemBytes (items : List Item) : List (BitVec 8) := items.flatMap (·.bytes)

/-- The decoded instructions of an item list with their start and end offsets. -/
def layoutAt : Nat → List Item → List (Nat × Nat × DInstr)
  | _, [] => []
  | off, it :: rest =>
      match it.dec with
      | none => layoutAt (off + it.bytes.length) rest
      | some x => (off, off + it.bytes.length, x) :: layoutAt (off + it.bytes.length) rest

/-- Decode a whole stream into instructions tagged with their start and end
    offsets; the fuel bounds the instruction count. -/
def decodeAt : Nat → Nat → List (BitVec 8) → Option (List (Nat × Nat × DInstr))
  | 0, _, bs => if bs.isEmpty then some [] else none
  | n + 1, off, bs =>
      if bs.isEmpty then some []
      else
        match decodeLinstr bs with
        | some (x, r) =>
            (decodeAt n (off + (bs.length - r.length)) r).map
              ((off, off + (bs.length - r.length), x) :: ·)
        | none => none

/-- **Prefix-freeness.** Two byte strings that each decode, in front of every
    continuation, to one instruction and that continuation are equal as soon as
    one is a prefix of the other's stream; the instructions and continuations
    agree too. -/
theorem decodeLinstr_prefix_free {e₁ e₂ r₁ r₂ : List (BitVec 8)} {x₁ x₂ : DInstr}
    (h₁ : ∀ rest, decodeLinstr (e₁ ++ rest) = some (x₁, rest))
    (h₂ : ∀ rest, decodeLinstr (e₂ ++ rest) = some (x₂, rest))
    (h : e₁ ++ r₁ = e₂ ++ r₂) : e₁ = e₂ ∧ x₁ = x₂ ∧ r₁ = r₂ := by
  have h3 := h₁ r₁
  rw [h, h₂ r₂] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨hx, hr⟩ := h3
  subst hr
  exact ⟨List.append_cancel_right h, hx.symm, rfl⟩

theorem decodeAt_nil (n off : Nat) : decodeAt n off [] = some [] := by
  cases n <;> rfl

/-- The stream of an item list decodes to its layout. -/
theorem decodeAt_items (items : List Item) (hok : ∀ it ∈ items, ItemOK it) :
    ∀ n off, (layoutAt off items).length ≤ n →
      decodeAt n off (itemBytes items) = some (layoutAt off items) := by
  induction items with
  | nil => intro n off _; exact decodeAt_nil n off
  | cons it rest ih =>
    intro n off hn
    have hit := hok it List.mem_cons_self
    have ih' := ih (fun j hj => hok j (List.mem_cons_of_mem _ hj))
    unfold ItemOK at hit
    cases hdec : it.dec with
    | none =>
      rw [hdec] at hit
      simp only [layoutAt, hdec, hit, List.length_nil, Nat.add_zero] at hn ⊢
      simpa [itemBytes, hit] using ih' n off hn
    | some x =>
      rw [hdec] at hit
      obtain ⟨hne, hdecode⟩ := hit
      simp only [layoutAt, hdec, List.length_cons] at hn ⊢
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hbs : itemBytes (it :: rest) = it.bytes ++ itemBytes rest := by
        simp [itemBytes]
      have hemp : (it.bytes ++ itemBytes rest).isEmpty = false := by
        cases hb : it.bytes with
        | nil => exact absurd hb hne
        | cons b t => rfl
      have hlen : (it.bytes ++ itemBytes rest).length - (itemBytes rest).length
          = it.bytes.length := by
        rw [List.length_append]; omega
      rw [hbs, decodeAt, hemp]
      simp only [Bool.false_eq_true, ite_false, hdecode, hlen]
      rw [ih' m (off + it.bytes.length) (by omega)]
      rfl

/-- **Agreement with the straight-line decoder.** A stream `decodeJStream`
    decodes is decoded by `decodeAt` to the same instructions. -/
theorem decodeAt_of_decodeJStream :
    ∀ (n off : Nat) (bs : List (BitVec 8)) (c : List (JInstr 64)),
      decodeJStream n bs = some c →
        (decodeAt n off bs).map (List.map (·.2.2)) = some (c.map DInstr.op) := by
  intro n
  induction n with
  | zero =>
    intro off bs c h
    simp only [decodeJStream] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      simp [decodeAt, he]
    · exact absurd h (by simp)
  | succ n ih =>
    intro off bs c h
    simp only [decodeJStream] at h
    cases hj : decodeJ1 bs with
    | none => rw [hj] at h; exact absurd h (by simp)
    | some p =>
      obtain ⟨i, rest⟩ := p
      simp only [hj] at h
      cases hr : decodeJStream n rest with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some c' =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hne : bs.isEmpty = false := by
          cases bs with
          | nil => simp [decodeJ1] at hj
          | cons b t => rfl
        have ih' := ih (off + (bs.length - rest.length)) rest c' hr
        cases hd : decodeAt n (off + (bs.length - rest.length)) rest with
        | none => rw [hd] at ih'; exact absurd ih' (by simp)
        | some xs =>
          rw [hd] at ih'
          simp only [Option.map_some, Option.some.injEq] at ih'
          simp [decodeAt, hne, decodeLinstr_of_decodeJ1 hj, hd, ih']

/-! ## 6. Branch resolution -/

/-- A decoded program instruction: a branch and a call carry the index of their
    target instruction. -/
inductive RInstr where
  | op (i : JInstr 64)
  | jcc (cc : Nat) (target : Nat)
  | ret
  | push (r : String)
  | pop (r : String)
  | call (target : Nat)

/-- The effect of `pushq r`: `%rsp` lowered by eight, then `r` stored at `[%rsp]`. -/
def pushOps (r : String) : List (JInstr 64) :=
  [.lea "%rsp" "%rsp" "%rsp" 0 (-8), .storeMem "%rsp" 0 (.reg r)]

/-- The effect of `popq r`: `r` loaded from `[%rsp]`, then `%rsp` raised by eight. -/
def popOps (r : String) : List (JInstr 64) :=
  [.loadMem r "%rsp" 0, .lea "%rsp" "%rsp" "%rsp" 0 8]

/-- The stack effect of `call` with return index `ret`: `%rsp` lowered by eight, then
    `ret` stored at `[%rsp]`. The pushed word is the index of the instruction after the
    call, in place of the byte address the processor pushes. -/
def callOps (ret : Nat) : List (JInstr 64) :=
  [.lea "%rsp" "%rsp" "%rsp" 0 (-8), .storeMem "%rsp" 0 (.imm ret)]

/-- The stack effect of a `ret` that returns from a call: `%rsp` raised by eight. The
    return target is the index after the call, not the word at `[%rsp]`. -/
def retOps : List (JInstr 64) := [.lea "%rsp" "%rsp" "%rsp" 0 8]

/-- The straight-line effect of a stack instruction, `none` for the others. -/
def RInstr.stackOps? : RInstr → Option (List (JInstr 64))
  | .push r => some (pushOps r)
  | .pop r => some (popOps r)
  | _ => none

/-- Replace each branch displacement by the index of the instruction that
    starts at the target offset. -/
def resolveAll (xs : List (Nat × Nat × DInstr)) :
    List (Nat × Nat × DInstr) → Option (List RInstr)
  | [] => some []
  | (_, e, x) :: rest =>
      match x with
      | .op i => (resolveAll xs rest).map (.op i :: ·)
      | .ret => (resolveAll xs rest).map (.ret :: ·)
      | .push r => (resolveAll xs rest).map (.push r :: ·)
      | .pop r => (resolveAll xs rest).map (.pop r :: ·)
      | .jcc cc d =>
          match xs.findIdx? (fun y => decide ((y.1 : Int) = (e : Int) + d)) with
          | some j => (resolveAll xs rest).map (.jcc cc j :: ·)
          | none => none
      | .call d =>
          match xs.findIdx? (fun y => decide ((y.1 : Int) = (e : Int) + d)) with
          | some j => (resolveAll xs rest).map (.call j :: ·)
          | none => none

/-- Decode a byte stream to a program with index-resolved branches. -/
def decodeLprog (bs : List (BitVec 8)) : Option (List RInstr) :=
  (decodeAt bs.length 0 bs).bind fun xs => resolveAll xs xs

/-- The number of decoded instructions of an item list. -/
def decCount : List Item → Nat
  | [] => 0
  | it :: rest => (if it.dec.isSome then 1 else 0) + decCount rest

/-- The position of the first definition of label `l`: the index of the next
    decoded instruction and the byte offset, counted from `j` and `off`. -/
def labelPos (l : LLabel) : Nat → Nat → List Item → Option (Nat × Nat)
  | _, _, [] => none
  | j, off, it :: rest =>
      if it.label = some l then some (j, off)
      else labelPos l (if it.dec.isSome then j + 1 else j) (off + it.bytes.length) rest

/-- The program an item list denotes: each branch carries the index of the
    instruction following its target label's definition. -/
def expectedFrom (all : List Item) : List Item → Option (List RInstr)
  | [] => some []
  | it :: rest =>
      match it.dec with
      | none => expectedFrom all rest
      | some (.op i) => (expectedFrom all rest).map (.op i :: ·)
      | some .ret => (expectedFrom all rest).map (.ret :: ·)
      | some (.push r) => (expectedFrom all rest).map (.push r :: ·)
      | some (.pop r) => (expectedFrom all rest).map (.pop r :: ·)
      | some (.jcc cc _) =>
          match it.target.bind (fun l => labelPos l 0 0 all) with
          | some (j, _) => (expectedFrom all rest).map (.jcc cc j :: ·)
          | none => none
      | some (.call _) =>
          match it.target.bind (fun l => labelPos l 0 0 all) with
          | some (j, _) => (expectedFrom all rest).map (.call j :: ·)
          | none => none

/-- Well-formedness of the branches of `items`, laid out from offset `off` inside
    `all`: every branch names a label that `all` defines, an instruction follows
    that definition, and the branch displacement added to the end of the branch
    is the byte offset of the definition. -/
def branchOK (all : List Item) : Nat → List Item → Bool
  | _, [] => true
  | off, it :: rest =>
      (match it.dec with
        | some (.jcc _ d) =>
            match it.target.bind (fun l => labelPos l 0 0 all) with
            | some (j, t) =>
                decide ((t : Int) = ((off + it.bytes.length : Nat) : Int) + d)
                  && decide (j < decCount all)
            | none => false
        | some (.call d) =>
            match it.target.bind (fun l => labelPos l 0 0 all) with
            | some (j, t) =>
                decide ((t : Int) = ((off + it.bytes.length : Nat) : Int) + d)
                  && decide (j < decCount all)
            | none => false
        | _ => true)
      && branchOK all (off + it.bytes.length) rest

theorem layoutAt_length (items : List Item) :
    ∀ off, (layoutAt off items).length = decCount items := by
  induction items with
  | nil => intro off; rfl
  | cons it rest ih =>
    intro off
    cases hdec : it.dec with
    | none => simp [layoutAt, decCount, hdec, ih]
    | some x => simp [layoutAt, decCount, hdec, ih]; omega

theorem layoutAt_start_ge (items : List Item) :
    ∀ off y, y ∈ layoutAt off items → off ≤ y.1 := by
  induction items with
  | nil => intro off y hy; simp [layoutAt] at hy
  | cons it rest ih =>
    intro off y hy
    cases hdec : it.dec with
    | none =>
      simp only [layoutAt, hdec] at hy
      have := ih _ y hy; omega
    | some x =>
      simp only [layoutAt, hdec, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Nat.le_refl _
      · have := ih _ y hy; omega

theorem layoutAt_pairwise (items : List Item) (hok : ∀ it ∈ items, ItemOK it) :
    ∀ off, (layoutAt off items).Pairwise (fun a b => a.1 < b.1) := by
  induction items with
  | nil => intro off; simp [layoutAt]
  | cons it rest ih =>
    intro off
    have hit := hok it List.mem_cons_self
    have ih' := ih (fun j hj => hok j (List.mem_cons_of_mem _ hj))
    unfold ItemOK at hit
    cases hdec : it.dec with
    | none => simpa [layoutAt, hdec] using ih' _
    | some x =>
      rw [hdec] at hit
      have hpos : 0 < it.bytes.length := List.length_pos_iff.mpr hit.1
      simp only [layoutAt, hdec, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih' _⟩
      have := layoutAt_start_ge rest _ y hy
      show off < y.1
      omega

theorem layoutAt_head_start (items : List Item) (hok : ∀ it ∈ items, ItemOK it) :
    ∀ off y, (layoutAt off items)[0]? = some y → y.1 = off := by
  induction items with
  | nil => intro off y hy; simp [layoutAt] at hy
  | cons it rest ih =>
    intro off y hy
    have hit := hok it List.mem_cons_self
    have ih' := ih (fun j hj => hok j (List.mem_cons_of_mem _ hj))
    unfold ItemOK at hit
    cases hdec : it.dec with
    | none =>
      rw [hdec] at hit
      simp only [layoutAt, hdec, hit, List.length_nil, Nat.add_zero] at hy
      exact ih' off y hy
    | some x =>
      simp only [layoutAt, hdec, List.getElem?_cons_zero, Option.some.injEq] at hy
      rw [← hy]

theorem layoutAt_labelPos (l : LLabel) (items : List Item)
    (hok : ∀ it ∈ items, ItemOK it) :
    ∀ j0 off0 j t, labelPos l j0 off0 items = some (j, t) →
      j0 ≤ j ∧ ∀ y, (layoutAt off0 items)[j - j0]? = some y → y.1 = t := by
  induction items with
  | nil => intro j0 off0 j t h; simp [labelPos] at h
  | cons it rest ih =>
    intro j0 off0 j t h
    have hit := hok it List.mem_cons_self
    have hrest : ∀ j ∈ rest, ItemOK j := fun j hj => hok j (List.mem_cons_of_mem _ hj)
    have ih' := ih hrest
    simp only [labelPos] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, fun y hy => ?_⟩
      rw [Nat.sub_self] at hy
      exact layoutAt_head_start (it :: rest) hok _ y hy
    · unfold ItemOK at hit
      cases hdec : it.dec with
      | none =>
        rw [hdec] at hit
        simp only [hdec, Option.isSome_none, Bool.false_eq_true, ite_false, hit,
          List.length_nil, Nat.add_zero] at h
        obtain ⟨hle, hy⟩ := ih' j0 off0 j t h
        refine ⟨hle, fun y hyy => hy y ?_⟩
        simpa [layoutAt, hdec, hit] using hyy
      | some x =>
        simp only [hdec, Option.isSome_some, ite_true] at h
        obtain ⟨hle, hy⟩ := ih' (j0 + 1) _ j t h
        refine ⟨by omega, fun y hyy => hy y ?_⟩
        have hj : j - j0 = (j - (j0 + 1)) + 1 := by omega
        simpa [layoutAt, hdec, hj] using hyy

theorem findIdx?_of_pairwise (xs : List (Nat × Nat × DInstr))
    (hp : xs.Pairwise (fun a b => a.1 < b.1)) :
    ∀ k y, xs[k]? = some y →
      xs.findIdx? (fun z => decide ((z.1 : Int) = (y.1 : Int))) = some k := by
  induction xs with
  | nil => intro k y h; simp at h
  | cons a t ih =>
    intro k y h
    rw [List.pairwise_cons] at hp
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.findIdx?_cons]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have hmem : y ∈ t := List.mem_of_getElem? h
      have hlt := hp.1 y hmem
      have hne : ¬ ((a.1 : Int) = (y.1 : Int)) := by omega
      rw [List.findIdx?_cons]
      simp only [hne, decide_false, Bool.false_eq_true, ite_false, ih hp.2 k y h,
        Option.map_some]

/-- Resolving the layout of `items` inside `all` yields the program `items`
    denotes. -/
theorem resolveAll_layout (all : List Item) (hok : ∀ it ∈ all, ItemOK it) :
    ∀ items off, branchOK all off items = true →
      resolveAll (layoutAt 0 all) (layoutAt off items) = expectedFrom all items := by
  intro items
  induction items with
  | nil => intro off _; rfl
  | cons it rest ih =>
    intro off hbr
    simp only [branchOK, Bool.and_eq_true] at hbr
    obtain ⟨hhead, htail⟩ := hbr
    have ih' := ih _ htail
    cases hdec : it.dec with
    | none => simpa [layoutAt, expectedFrom, hdec] using ih'
    | some x =>
      cases x with
      | op i => simp [layoutAt, expectedFrom, hdec, resolveAll, ih']
      | ret => simp [layoutAt, expectedFrom, hdec, resolveAll, ih']
      | push r => simp [layoutAt, expectedFrom, hdec, resolveAll, ih']
      | pop r => simp [layoutAt, expectedFrom, hdec, resolveAll, ih']
      | jcc cc d =>
        rw [hdec] at hhead
        simp only at hhead
        cases htgt : it.target.bind (fun l => labelPos l 0 0 all) with
        | none => rw [htgt] at hhead; simp at hhead
        | some p =>
          obtain ⟨j, t⟩ := p
          rw [htgt] at hhead
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
          obtain ⟨ht, hj⟩ := hhead
          obtain ⟨l, _, hl⟩ :
              ∃ l, it.target = some l ∧ labelPos l 0 0 all = some (j, t) := by
            cases htg : it.target with
            | none => rw [htg] at htgt; simp at htgt
            | some l => exact ⟨l, rfl, by simpa [htg] using htgt⟩
          have hlen := layoutAt_length all 0
          obtain ⟨y, hy⟩ : ∃ y, (layoutAt 0 all)[j]? = some y := by
            have : j < (layoutAt 0 all).length := by omega
            exact ⟨_, List.getElem?_eq_getElem this⟩
          have hy1 : y.1 = t := (layoutAt_labelPos l all hok 0 0 j t hl).2 y (by simpa using hy)
          have hfind := findIdx?_of_pairwise _ (layoutAt_pairwise all hok 0) j y hy
          rw [hy1, ht] at hfind
          simp only [layoutAt, expectedFrom, hdec, resolveAll, htgt, hfind, ih']
      | call d =>
        rw [hdec] at hhead
        simp only at hhead
        cases htgt : it.target.bind (fun l => labelPos l 0 0 all) with
        | none => rw [htgt] at hhead; simp at hhead
        | some p =>
          obtain ⟨j, t⟩ := p
          rw [htgt] at hhead
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
          obtain ⟨ht, hj⟩ := hhead
          obtain ⟨l, _, hl⟩ :
              ∃ l, it.target = some l ∧ labelPos l 0 0 all = some (j, t) := by
            cases htg : it.target with
            | none => rw [htg] at htgt; simp at htgt
            | some l => exact ⟨l, rfl, by simpa [htg] using htgt⟩
          have hlen := layoutAt_length all 0
          obtain ⟨y, hy⟩ : ∃ y, (layoutAt 0 all)[j]? = some y := by
            have : j < (layoutAt 0 all).length := by omega
            exact ⟨_, List.getElem?_eq_getElem this⟩
          have hy1 : y.1 = t := (layoutAt_labelPos l all hok 0 0 j t hl).2 y (by simpa using hy)
          have hfind := findIdx?_of_pairwise _ (layoutAt_pairwise all hok 0) j y hy
          rw [hy1, ht] at hfind
          simp only [layoutAt, expectedFrom, hdec, resolveAll, htgt, hfind, ih']

theorem decCount_le_bytes (items : List Item) (hok : ∀ it ∈ items, ItemOK it) :
    decCount items ≤ (itemBytes items).length := by
  induction items with
  | nil => simp [decCount]
  | cons it rest ih =>
    have hit := hok it List.mem_cons_self
    have ih' := ih (fun j hj => hok j (List.mem_cons_of_mem _ hj))
    unfold ItemOK at hit
    have hbs : itemBytes (it :: rest) = it.bytes ++ itemBytes rest := by simp [itemBytes]
    rw [hbs, List.length_append]
    cases hdec : it.dec with
    | none => simp [decCount, hdec]; omega
    | some x =>
      rw [hdec] at hit
      have hpos : 0 < it.bytes.length := List.length_pos_iff.mpr hit.1
      simp [decCount, hdec]; omega

/-- **Program round trip.** The byte stream of a well-formed item list decodes
    to the program the list denotes. -/
theorem decodeLprog_items (items : List Item) (hok : ∀ it ∈ items, ItemOK it)
    (hbr : branchOK items 0 items = true) :
    decodeLprog (itemBytes items) = expectedFrom items items := by
  have hfuel : (layoutAt 0 items).length ≤ (itemBytes items).length := by
    rw [layoutAt_length]; exact decCount_le_bytes items hok
  rw [decodeLprog, decodeAt_items items hok _ 0 hfuel]
  exact resolveAll_layout items hok items 0 hbr

/-! ## 6b. Bodies built from decodable shapes

A `Shape` says what one `LinstrR` decodes to: nothing, a straight-line
instruction, or a branch to a label. A body whose instructions each have a
shape is an item list, and the program round trip applies to `encodeLcmd`. -/

/-- What one body instruction decodes to. -/
inductive Shape where
  | skip
  | op (i : JInstr 64)
  | jcc (cc : Nat) (l : LLabel)
  | call (l : LLabel)
  /-- A call of a named symbol: the bytes of a call, whose displacement the encoder of the
      function computes at the label `l`, with no target label. -/
  | callSym (l : LLabel)

/-- The decoded instruction of a shape under a displacement resolver. -/
def Shape.dec : Shape → (LLabel → Int) → Option DInstr
  | .skip, _ => none
  | .op i, _ => some (.op i)
  | .jcc cc l, d => some (.jcc cc (wrap32 (d l)))
  | .call l, d => some (.call (wrap32 (d l)))
  | .callSym l, d => some (.call (wrap32 (d l)))

/-- The label a shape branches to or calls. -/
def Shape.target : Shape → Option LLabel
  | .jcc _ l => some l
  | .call l => some l
  | _ => none

/-- The label an instruction defines. -/
def labelOf : LinstrR → Option LLabel
  | .Llabel _ l => some l
  | _ => none

/-- Under every resolver and either branch form the instruction's bytes decode to the
    shape. -/
def ShapeOK (P : Params) (i : LinstrR) (sh : Shape) : Prop :=
  ∀ (d : LLabel → Int) (fl : Bool),
    ItemOK ⟨encodeLinstrR P.frame P.spillW d i P.qsaveB fl, sh.dec d, none, none, none⟩

/-- The item list of a body laid out from offset `off`. -/
def itemsFrom (P : Params) : Nat → Lcmd → List Shape → List Item
  | off, instr :: body, sh :: shs =>
      { bytes := P.encAt off instr.li_i, dec := sh.dec (P.dispAt off instr.li_i),
        label := labelOf instr.li_i, target := sh.target }
        :: itemsFrom P (off + P.lenAt off instr.li_i) body shs
  | _, _, _ => []

theorem itemBytes_itemsFrom (P : Params) {body : Lcmd} {shs : List Shape}
    (h : List.Forall₂ (fun instr sh => ShapeOK P instr.li_i sh) body shs) :
    ∀ off, itemBytes (itemsFrom P off body shs) = encodeFrom P off body := by
  induction h with
  | nil => intro off; rfl
  | cons _ _ ih =>
    intro off
    simp only [itemsFrom, encodeFrom, itemBytes, List.flatMap_cons]
    exact congrArg _ (ih _)

theorem itemsFrom_ok (P : Params) {body : Lcmd} {shs : List Shape}
    (h : List.Forall₂ (fun instr sh => ShapeOK P instr.li_i sh) body shs) :
    ∀ off, ∀ it ∈ itemsFrom P off body shs, ItemOK it := by
  induction h with
  | nil => intro off it hit; cases hit
  | cons hab _ ih =>
    intro off it hit
    simp only [itemsFrom, List.mem_cons] at hit
    rcases hit with rfl | hit
    · exact hab _ _
    · exact ih _ it hit

/-- **Body round trip.** A body whose instructions all have shapes, with
    well-formed branches, decodes to the program its item list denotes. -/
theorem decodeLprog_encodeLcmd (body : Lcmd) (shs : List Shape)
    (h : List.Forall₂ (fun instr sh => ShapeOK (Params.ofBody body) instr.li_i sh) body shs)
    (hbr : branchOK (itemsFrom (Params.ofBody body) 0 body shs) 0
      (itemsFrom (Params.ofBody body) 0 body shs) = true) :
    decodeLprog (encodeLcmd body)
      = expectedFrom (itemsFrom (Params.ofBody body) 0 body shs)
          (itemsFrom (Params.ofBody body) 0 body shs) := by
  rw [encodeLcmd_eq_encodeFrom, ← itemBytes_itemsFrom _ h 0]
  exact decodeLprog_items _ (itemsFrom_ok _ h 0) hbr

/-- A label definition carries no bytes. -/
theorem shapeOK_label (P : Params) (k : LabelKind) (l : LLabel) :
    ShapeOK P (.Llabel k l) .skip := fun _ _ => rfl

/-- The body's `Lret` carries no bytes; the function wrapper lays down `ret`. -/
theorem shapeOK_ret (P : Params) : ShapeOK P .Lret .skip := fun _ _ => rfl

/-- A conditional branch decodes to a branch to its label, in either the `rel8`
    or the `rel32` form. -/
theorem shapeOK_cond (P : Params) (cc : String) (l : LLabel) :
    ShapeOK P (.Lcond (.reg cc) l) (.jcc (ccNibble cc) l) := by
  intro d fl
  refine ItemOK_of_decode fun rest => ?_
  simp only [encodeLinstrR]
  split
  · rename_i h8
    have h8' : fitsRel8 (d l) = true := by simpa using (Bool.and_eq_true_iff.mp h8).2
    have hok : dispOk (d l) = true := by simpa [fitsRel8, dispOk] using h8'
    rw [decodeLinstr_jcc8 cc (d l) rest hok,
      wrap32_of_dispOk32 _ (dispOk32_of_dispOk _ hok)]
  · exact decodeLinstr_jcc32_wrap cc (d l) rest

/-- A call decodes to a call of its label (always the `rel32` form). -/
theorem shapeOK_call (P : Params) (ra : Option String) (f : String) (l : LLabel) :
    ShapeOK P (.Lcall ra (f, l)) (.call l) := by
  intro d fl
  refine ItemOK_of_decode fun rest => ?_
  exact decodeLinstr_call32_wrap (d l) rest

/-- A call of a named symbol decodes to a call of its displacement, with no target label. -/
theorem shapeOK_callSym (P : Params) (ra : Option String) (f : String) (l : LLabel) :
    ShapeOK P (.Lcall ra (f, l)) (.callSym l) := by
  intro d fl
  refine ItemOK_of_decode fun rest => ?_
  exact decodeLinstr_call32_wrap (d l) rest

/-- A straight-line `Lopn` whose bytes are those of a decodable item has that
    item's shape. -/
theorem shapeOK_lopn (P : Params) (ds : List LOperand) (o : String) (ss : List LOperand)
    (bytes : List (BitVec 8)) (x : JInstr 64)
    (hb : encodeLopn P.frame P.spillW (.Lopn ds o ss) P.qsaveB = bytes)
    (hok : ItemOK ⟨bytes, some (.op x), none, none, none⟩) :
    ShapeOK P (.Lopn ds o ss) (.op x) := by
  intro d fl
  have : encodeLinstrR P.frame P.spillW d (.Lopn ds o ss) P.qsaveB fl = bytes := hb
  rw [this]; exact hok

/-! ## 7. The binary logical loop kernels -/

/-- The limb operation of `mpn_and_n_loop_owned` (`opn = "AND:64"`) and
    `mpn_xor_n_loop_owned` (`opn = "XOR:64"`), through the store of the result. -/
def andMid (opn cpy : String) : List LinstrR :=
  [ .Lopn [.reg "R9"] "MOV:64" [.reg "RBP"]
  , .Lopn [.reg "R9"] opn [.reg "R9", .reg "R8"]
  , .Lopn [.reg "RBP"] cpy [.reg "R9"]
  , .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"]
  , .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RBP"] ]

/-- The limb operation of `mpn_ior_n_loop_owned`, `(a ^ b) ^ (a & b)`, through
    the store of the result. -/
def iorMid (cpy : String) : List LinstrR :=
  [ .Lopn [.reg "R9"] "MOV:64" [.reg "RBP"]
  , .Lopn [.reg "R9"] "XOR:64" [.reg "R9", .reg "R8"]
  , .Lopn [.reg "R10"] "MOV:64" [.reg "RBP"]
  , .Lopn [.reg "R10"] "AND:64" [.reg "R10", .reg "R8"]
  , .Lopn [.reg "RBP"] "MOV:64" [.reg "R9"]
  , .Lopn [.reg "RBP"] "XOR:64" [.reg "RBP", .reg "R10"]
  , .Lopn [.reg "R8"] cpy [.reg "RBP"]
  , .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"]
  , .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R8"] ]

/-- The `Lcmd` of a runtime-length binary logical loop around the limb operation
    `mid`. The mnemonic `cpy` of the index copy is a parameter: the export writes
    that copy, and the one inside `mid`, as the count-0 shift `"SHL:0:64"`. -/
def binLoopBody (mid : List LinstrR) (cpy : String) : Lcmd :=
  ([ .Lopn [.reg "qsave.RDI"] "MOVQ" [.reg "RDI"]
   , .Lopn [.reg "qsave.RSI"] "MOVQ" [.reg "RSI"]
   , .Lopn [.reg "qsave.RBX"] "MOVQ" [.reg "RBX"]
   , .Lopn [.reg "qsave.RBP"] "MOVQ" [.reg "RBP"]
   , .Lopn [.reg "qsave.R12"] "MOVQ" [.reg "R12"]
   , .Lopn [.reg "qsave.R13"] "MOVQ" [.reg "R13"]
   , .Lopn [.reg "qsave.R14"] "MOVQ" [.reg "R14"]
   , .Lopn [.reg "qsave.R15"] "MOVQ" [.reg "R15"]
   , .Lopn [.reg "R14"] "MOVQ" [.reg "RSI"]
   , .Lopn [.reg "qsave.RDX"] "MOVQ" [.reg "RDX"]
   , .Lopn [.reg "qsave.RCX"] "MOVQ" [.reg "RCX"]
   , .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RDI"]
   , .Lopn [.reg "RCX"] "MOVQ" [.reg "qsave.RSI"]
   , .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RCX"]
   , .Lopn [.reg "RBX"] "MOV:64" [.reg "RBX"]
   , .Lopn [.reg "RAX"] "MOV:64" [.imm 0]
   , .Lopn [.reg "RDI"] "MOV:64" [.reg "RSI"]
   , .Lopn [.reg "RDI"] "CMP:64" [.reg "RDI", .imm 0]
   , .Lcond (.reg "Z") 1073741828
   , .Llabel .internal 4
   , .Lopn [.reg "RSI"] cpy [.reg "RAX"]
   , .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"]
   , .Lopn [.reg "RBP"] "LOADIDX" [.arrIdx "R14" "RSI" 8]
   , .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"]
   , .Lopn [.reg "R8"] "LOADIDX" [.arrIdx "R14" "RSI" 8] ] ++ mid ++
   [ .Lopn [.reg "RBX"] "MOV:64" [.reg "RBX"]
   , .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .imm 1]
   , .Lopn [.reg "RDI"] "SUB:64" [.reg "RDI", .imm 1]
   , .Lopn [.reg "RDI"] "CMP:64" [.reg "RDI", .reg "RCX"]
   , .Lopn [.reg "RDI"] "CMP:64" [.reg "RDI", .reg "RDX"]
   , .Lopn [.reg "RDI"] "CMP:64" [.reg "RDI", .imm 0]
   , .Lcond (.reg "NZ") 4
   , .Llabel .internal 1073741828
   , .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"]
   , .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"]
   , .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"]
   , .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"]
   , .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"]
   , .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"]
   , .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

/-! ### Items of the shapes the kernels use -/

/-- `MOV %r, off(%rsp)`. -/
def mkStore (r : Nat) (off : Int) : Item :=
  ⟨encRspMem 1 0x89 r off, some (.op (.storeMem "%rsp" off (.reg (regName r)))), none, none, none⟩
/-- `MOV off(%rsp), %r`. -/
def mkLoad (r : Nat) (off : Int) : Item :=
  ⟨encRspMem 1 0x8b r off, some (.op (.loadMem (regName r) "%rsp" off)), none, none, none⟩
/-- A reg-reg legacy ALU/`MOV` op `op %s, %d`. -/
def mkAlu (op : Nat) (mk : String → JOperand → JInstr 64) (d s : Nat) : Item :=
  ⟨encAluRRw 1 op d s, some (.op (mk (regName d) (.reg (regName s)))), none, none, none⟩
/-- `MOV %s, %d`. -/
def mkMov (d s : Nat) : Item :=
  ⟨encAluRRw 1 0x89 d s, some (.op (.mov (regName d) (.reg (regName s)))), none, none, none⟩
/-- `CMP %s, %d`. -/
def mkCmp (d s : Nat) : Item :=
  ⟨encAluRRw 1 0x39 d s, some (.op (.cmp (regName d) (.reg (regName s)))), none, none, none⟩
/-- `MOV $v, %d`. -/
def mkMovImm (d v : Nat) : Item :=
  ⟨encMovImmw 1 d v, some (.op (.mov (regName d) (.imm v))), none, none, none⟩
/-- A group-1 op with a sign-extended `imm8`. -/
def mkImm8 (digit : Nat) (mk : String → JOperand → JInstr 64) (d v : Nat) : Item :=
  ⟨encAluImm8 1 digit d v, some (.op (mk (regName d) (.imm v))), none, none, none⟩
/-- `MOV (%base,%idx,8), %r`. -/
def mkLoadIdx (r base idx : Nat) : Item :=
  ⟨encMemMovSibw 1 0x8b r base idx 8,
    some (.op (.loadMemIdx (regName r) (regName base) (regName idx) 8)), none, none, none⟩
/-- `MOV %r, (%base,%idx,8)`. -/
def mkStoreIdx (r base idx : Nat) : Item :=
  ⟨encMemMovSibw 1 0x89 r base idx 8,
    some (.op (.storeMemIdx (regName base) (regName idx) 8 (.reg (regName r)))), none, none, none⟩
/-- `jcc rel8` to label `l`. -/
def mkJcc8 (cc : String) (d : Int) (l : LLabel) : Item :=
  ⟨encJcc8 cc d, some (.jcc (ccNibble cc) d), none, some l, none⟩
/-- The definition of label `l`. -/
def mkLabel (l : LLabel) : Item := ⟨[], none, some l, none, none⟩
/-- The frame `leaq disp(%rsp), %rsp`. -/
def mkLea (disp : Int) : Item :=
  ⟨encLeaRspFrame disp, some (.op (.lea "%rsp" "%rsp" "%rsp" 0 disp)), none, none, none⟩
/-- `ret`. -/
def mkRet : Item := ⟨LeafBytes.encRet, some .ret, none, none, none⟩

theorem mkStore_ok (r : Nat) (off : Int) (hr : r < 16) (h : dispOk32 off = true) :
    ItemOK (mkStore r off) :=
  ItemOK_of_decode fun rest => decodeLinstr_rspStore r off rest hr h
theorem mkLoad_ok (r : Nat) (off : Int) (hr : r < 16) (h : dispOk32 off = true) :
    ItemOK (mkLoad r off) :=
  ItemOK_of_decode fun rest => decodeLinstr_rspLoad r off rest hr h
theorem mkAlu_ok (op : Nat) (mk : String → JOperand → JInstr 64) (d s : Nat)
    (hd : d < 16) (hs : s < 16) (hop : aluTableOp op = true)
    (halu : aluMnemonic op = some mk) : ItemOK (mkAlu op mk d s) :=
  ItemOK_of_decode fun rest => decodeLinstr_aluRR op mk d s rest hd hs hop halu
theorem mkMov_ok (d s : Nat) (hd : d < 16) (hs : s < 16) : ItemOK (mkMov d s) :=
  ItemOK_of_decode fun rest => decodeLinstr_movRR d s rest hd hs
theorem mkCmp_ok (d s : Nat) (hd : d < 16) (hs : s < 16) : ItemOK (mkCmp d s) :=
  ItemOK_of_decode fun rest => decodeLinstr_cmpRR d s rest hd hs
theorem mkMovImm_ok (d v : Nat) (hd : d < 16) (hv : v < 2 ^ 64) (hf : fitsImm32S v = true) :
    ItemOK (mkMovImm d v) :=
  ItemOK_of_decode fun rest => decodeLinstr_movImm d v rest hd hv hf
theorem mkImm8_ok (digit : Nat) (mk : String → JOperand → JInstr 64) (d v : Nat)
    (hdig : digit < 8) (hd : d < 16) (hv : fitsImm8S 1 v = true)
    (halu : aluImm8Mnemonic digit = some mk) : ItemOK (mkImm8 digit mk d v) :=
  ItemOK_of_decode fun rest => decodeLinstr_aluImm8 digit mk d v rest hdig hd hv halu
theorem mkLoadIdx_ok (r base idx : Nat) (hr : r < 16) (hbase : base < 16)
    (hidx : idx < 16) (hb5 : base &&& 7 ≠ 5) (hi4 : idx ≠ 4) :
    ItemOK (mkLoadIdx r base idx) :=
  ItemOK_of_decode fun rest => decodeLinstr_loadIdx8 r base idx rest hr hbase hidx hb5 hi4
theorem mkStoreIdx_ok (r base idx : Nat) (hr : r < 16) (hbase : base < 16)
    (hidx : idx < 16) (hb5 : base &&& 7 ≠ 5) (hi4 : idx ≠ 4) :
    ItemOK (mkStoreIdx r base idx) :=
  ItemOK_of_decode fun rest => decodeLinstr_storeIdx8 r base idx rest hr hbase hidx hb5 hi4
theorem mkJcc8_ok (cc : String) (d : Int) (l : LLabel) (h : dispOk d = true) :
    ItemOK (mkJcc8 cc d l) :=
  ItemOK_of_decode fun rest => decodeLinstr_jcc8 cc d rest h
theorem mkLabel_ok (l : LLabel) : ItemOK (mkLabel l) := rfl
theorem mkLea_ok (disp : Int) (h0 : disp ≠ 0) (h : dispOk32 disp = true) :
    ItemOK (mkLea disp) :=
  ItemOK_of_decode fun rest => decodeLinstr_leaRsp disp rest h0 h
theorem mkRet_ok : ItemOK mkRet := ItemOK_of_decode decodeLinstr_ret

/-! ### The function as an item list -/

/-- The items of the limb operation `andMid`, at ALU opcode `op`. -/
def andMidItems (op : Nat) (mk : String → JOperand → JInstr 64) : List Item :=
  [ mkMov 9 5, mkAlu op mk 9 8, mkMov 5 9, mkLoad 14 56,
    mkStoreIdx 5 14 6 ]

/-- The items of the limb operation `iorMid`. -/
def iorMidItems : List Item :=
  [ mkMov 9 5, mkAlu 0x31 .xor_ 9 8, mkMov 10 5,
    mkAlu 0x21 .and_ 10 8, mkMov 5 9, mkAlu 0x31 .xor_ 5 10,
    mkMov 8 5, mkLoad 14 56, mkStoreIdx 8 14 6 ]

/-- The whole function of a binary logical loop as an item list: the frame
    `leaq`, the body around the limb items `mid`, the closing `leaq` and `ret`.
    `dz` is the displacement of the zero-trip guard and `dnz` of the back-edge. -/
def binItems (mid : List Item) (dz dnz : Int) : List Item :=
  [ mkLea (-64)
  , mkStore 7 56, mkStore 6 48, mkStore 3 40, mkStore 5 32, mkStore 12 24
  , mkStore 13 16, mkStore 14 8, mkStore 15 0
  , mkMov 14 6
  , mkStore 2 (-8), mkStore 1 (-16)
  , mkLoad 3 56, mkLoad 1 48, mkLoad 6 (-16)
  , mkMov 3 3, mkMovImm 0 0, mkMov 7 6, mkImm8 7 .cmp 7 0
  , mkJcc8 "Z" dz 1073741828
  , mkLabel 4
  , mkMov 6 0, mkLoad 14 48, mkLoadIdx 5 14 6, mkLoad 14 (-8)
  , mkLoadIdx 8 14 6 ] ++ mid ++
  [ mkMov 3 3, mkImm8 0 .add 0 1, mkImm8 5 .sub 7 1, mkCmp 7 1, mkCmp 7 2
  , mkImm8 7 .cmp 7 0
  , mkJcc8 "NZ" dnz 4
  , mkLabel 1073741828
  , mkLoad 3 40, mkLoad 5 32, mkLoad 12 24, mkLoad 13 16, mkLoad 14 8, mkLoad 15 0
  , mkLea 64, mkRet ]

/-- Discharge `ItemOK` for an item built by one of the `mk*` constructors over
    literal operands. -/
macro "item_ok" : tactic =>
  `(tactic| first
    | exact mkLabel_ok _
    | exact mkRet_ok
    | (refine mkStore_ok _ _ ?_ ?_ <;> decide)
    | (refine mkLoad_ok _ _ ?_ ?_ <;> decide)
    | (refine mkAlu_ok _ _ _ _ ?_ ?_ ?_ ?_ <;> first | assumption | decide | rfl)
    | (refine mkMov_ok _ _ ?_ ?_ <;> decide)
    | (refine mkCmp_ok _ _ ?_ ?_ <;> decide)
    | (refine mkMovImm_ok _ _ ?_ ?_ ?_ <;> decide)
    | (refine mkImm8_ok _ _ _ _ ?_ ?_ ?_ ?_ <;> first | decide | rfl)
    | (refine mkLoadIdx_ok _ _ _ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (refine mkStoreIdx_ok _ _ _ ?_ ?_ ?_ ?_ ?_ <;> decide)
    | (refine mkJcc8_ok _ _ _ ?_ <;> first | assumption | decide)
    | (refine mkLea_ok _ ?_ ?_ <;> decide))

theorem ok_nil : ∀ it ∈ ([] : List Item), ItemOK it := by
  intro it h; cases h

theorem ok_cons {a : Item} {l : List Item} (ha : ItemOK a) (hl : ∀ it ∈ l, ItemOK it) :
    ∀ it ∈ a :: l, ItemOK it := by
  intro it h
  rcases List.mem_cons.mp h with rfl | h
  · exact ha
  · exact hl it h

theorem ok_append {l₁ l₂ : List Item} (h₁ : ∀ it ∈ l₁, ItemOK it)
    (h₂ : ∀ it ∈ l₂, ItemOK it) : ∀ it ∈ l₁ ++ l₂, ItemOK it := by
  intro it h
  rcases List.mem_append.mp h with h | h
  · exact h₁ it h
  · exact h₂ it h

/-- Discharge `ItemOK` over a literal list of `mk*` items. -/
macro "items_ok" : tactic =>
  `(tactic| repeat' (first | exact ok_nil | refine ok_cons ?_ ?_ | item_ok))

section
attribute [local irreducible] mkStore mkLoad mkAlu mkMov mkCmp mkMovImm mkImm8 mkLoadIdx
  mkStoreIdx mkJcc8 mkLabel mkLea mkRet

theorem andMidItems_ok (op : Nat) (mk : String → JOperand → JInstr 64)
    (hop : aluTableOp op = true) (halu : aluMnemonic op = some mk) :
    ∀ it ∈ andMidItems op mk, ItemOK it := by
  unfold andMidItems
  items_ok

theorem iorMidItems_ok : ∀ it ∈ iorMidItems, ItemOK it := by
  unfold iorMidItems
  items_ok

theorem binItems_ok (mid : List Item) (dz dnz : Int) (hmid : ∀ it ∈ mid, ItemOK it)
    (hz : dispOk dz = true) (hnz : dispOk dnz = true) :
    ∀ it ∈ binItems mid dz dnz, ItemOK it := by
  unfold binItems
  refine ok_append (ok_append ?_ hmid) ?_ <;> items_ok

end

/-! ### Instructions the body encoder cannot tell apart

`tagShiftCount` reads the count of a count-in-tag shift with `String.toNat?`,
which does not reduce in the kernel. The count-0 shift between two distinct
registers encodes as the copy `MOV:64`; the results below transport an encoding
along such a replacement, so the closed evaluations run on the `MOV:64` form. -/

/-- The count-0 shift between distinct general-purpose registers encodes as the
    register copy. -/
theorem encodeLopn_shl0 (f w q : Nat) (dn sn : String)
    (h0 : tagShiftCount "SHL:0" = 0)
    (hd : isGpName dn = true) (hs : isGpName sn = true) (hne : (dn == sn) = false) :
    encodeLopn f w (.Lopn [.reg dn] "SHL:0:64" [.reg sn]) q
      = encAluRRw 1 0x89 (gpNumU dn) (gpNumU sn) := by
  have hbind : (isCarryOutBinding "SHL:0:64" || isMulHiBinding "SHL:0:64") = false := by
    decide +kernel
  have hstrip : stripWidthTag "SHL:0:64" = "SHL:0" := by decide +kernel
  have hw : LprogBytes.rexW (mnemWidth "SHL:0:64") = 1 := by decide +kernel
  have hmulx : ("SHL:0" == "MULX") = false := by decide +kernel
  have hmulxmem : ("SHL:0" == "MULXMEM") = false := by decide +kernel
  have hadx : adxPrefix "SHL:0" = none := by decide +kernel
  have htag : tagShiftExt "SHL:0" = some 4 := by decide +kernel
  simp only [encodeLopn, hbind, hstrip, hw, hmulx, hmulxmem, hadx, htag, hd, hs, hne, h0,
    Bool.false_eq_true, ite_false, Bool.and_self, ite_true]

/-- Two instructions with the same encoding under every resolver: equal, or two
    `Lopn`s with the same bytes. -/
def EncEq (f w q : Nat) (a b : Linstr) : Prop :=
  a.li_i = b.li_i ∨
    ∃ ds o ss ds' o' ss', a.li_i = .Lopn ds o ss ∧ b.li_i = .Lopn ds' o' ss' ∧
      encodeLopn f w (.Lopn ds o ss) q = encodeLopn f w (.Lopn ds' o' ss') q

theorem EncEq.enc {f w q : Nat} {a b : Linstr} (h : EncEq f w q a b) (d : LLabel → Int)
    (fl : Bool) :
    encodeLinstrR f w d a.li_i q fl = encodeLinstrR f w d b.li_i q fl := by
  rcases h with h | ⟨ds, o, ss, ds', o', ss', ha, hb, he⟩
  · rw [h]
  · rw [ha, hb]; exact he

theorem EncEq.len {f w q : Nat} {a b : Linstr} (h : EncEq f w q a b) (d : LLabel → Int) :
    instrLenAt f w d a.li_i q = instrLenAt f w d b.li_i q := by
  unfold instrLenAt; rw [h.enc d false]

/-- One step of `relaxPass`. -/
def relaxStep (f w q : Nat) (tbl : List (LLabel × Nat))
    (acc : Nat × List (LLabel × Nat)) (instr : Linstr) : Nat × List (LLabel × Nat) :=
  let (off, out) := acc
  match instr.li_i with
  | .Llabel _ l => (off, out ++ [(l, off)])
  | i =>
      let dispOf : LLabel → Int := fun t =>
        Int.ofNat (lookupLabel tbl t) - Int.ofNat (off + instrLenAt f w (fun _ => 0) i q)
      (off + instrLenAt f w dispOf i q, out)

theorem relaxPass_eq_foldl (f w q : Nat) (tbl : List (LLabel × Nat)) (body : Lcmd) :
    relaxPass f w tbl body q = (body.foldl (relaxStep f w q tbl) (0, [])).2 := rfl

theorem relaxStep_congr {f w q : Nat} {a b : Linstr} (h : EncEq f w q a b)
    (tbl : List (LLabel × Nat)) (acc : Nat × List (LLabel × Nat)) :
    relaxStep f w q tbl acc a = relaxStep f w q tbl acc b := by
  rcases h with h | ⟨ds, o, ss, ds', o', ss', ha, hb, he⟩
  · unfold relaxStep; rw [h]
  · have hl : ∀ d : LLabel → Int,
        instrLenAt f w d (.Lopn ds o ss) q = instrLenAt f w d (.Lopn ds' o' ss') q := by
      intro d; unfold instrLenAt; exact congrArg List.length he
    unfold relaxStep
    rw [ha, hb]
    simp only [hl]

theorem relaxPass_congr {f w q : Nat} {body body' : Lcmd}
    (h : List.Forall₂ (EncEq f w q) body body') (tbl : List (LLabel × Nat)) :
    relaxPass f w tbl body q = relaxPass f w tbl body' q := by
  rw [relaxPass_eq_foldl, relaxPass_eq_foldl]
  suffices hk : ∀ acc, body.foldl (relaxStep f w q tbl) acc
      = body'.foldl (relaxStep f w q tbl) acc by rw [hk]
  induction h with
  | nil => intro acc; rfl
  | cons hab _ ih =>
    intro acc
    rw [List.foldl_cons, List.foldl_cons, relaxStep_congr hab, ih]

theorem relaxFix_congr {f w q : Nat} {body body' : Lcmd}
    (h : List.Forall₂ (EncEq f w q) body body') :
    ∀ (fuel : Nat) (tbl : List (LLabel × Nat)),
      relaxFix f w q fuel tbl body = relaxFix f w q fuel tbl body' := by
  intro fuel
  induction fuel with
  | zero => intro tbl; rfl
  | succ n ih =>
    intro tbl
    simp only [relaxFix, relaxPass_congr h, ih]

theorem labelOffsets_congr {f w q : Nat} {body body' : Lcmd}
    (h : List.Forall₂ (EncEq f w q) body body') :
    labelOffsets f w body q = labelOffsets f w body' q := by
  unfold labelOffsets
  rw [h.length_eq, relaxPass_congr h, relaxFix_congr h]

theorem encodeFrom_congr (P : Params) {body body' : Lcmd}
    (h : List.Forall₂ (EncEq P.frame P.spillW P.qsaveB) body body') :
    ∀ off, encodeFrom P off body = encodeFrom P off body' := by
  induction h with
  | nil => intro off; rfl
  | @cons a b _ _ hab _ ih =>
    intro off
    have hlen : ∀ o, P.lenAt o a.li_i = P.lenAt o b.li_i := fun o => by
      unfold Params.lenAt; rw [hab.len (fun _ => 0), hab.len]
    have henc : ∀ o, P.encAt o a.li_i = P.encAt o b.li_i := fun o => by
      unfold Params.encAt Params.dispAt
      rw [hlen o, isLongForm, isLongForm, hab.len (fun _ => 0), hab.enc]
    simp only [encodeFrom, hlen, henc, ih]

/-! ### The function bytes -/

/-- The `.text` bytes of a function that saves no register by `push`: the frame
    `leaq`, the body, the closing `leaq`, `ret`. -/
def fundefBytes (P : Params) (body : Lcmd) : List (BitVec 8) :=
  encLeaRspFrame (-(Int.ofNat P.frame)) ++ encodeFrom P 0 body
    ++ encLeaRspFrame (Int.ofNat P.frame) ++ LeafBytes.encRet

theorem encodeLfundefBytes_eq (body : Lcmd) (hsaves : calleeSavedToSave body = []) :
    encodeLfundefBytes body = fundefBytes (Params.ofBody body) body := by
  simp [encodeLfundefBytes, fundefBytes, hsaves, encodeLcmd_eq_encodeFrom, Params.ofBody]

/-- **Function round trip.** A U64 body that saves no register by `push`, whose
    frame is `F` and qsave block `Q`, and that the encoder cannot tell apart from
    `body'`, decodes to the program of any well-formed item list carrying the
    function bytes of `body'`. -/
theorem decodeLprog_fundef (body body' : Lcmd) (F Q : Nat) (items : List Item)
    (hsaves : calleeSavedToSave body = [])
    (hframe : frameSize body = F) (hU64 : bodyIsU64 body = true)
    (hq : qsaveBytesFor body = Q)
    (hcong : List.Forall₂ (EncEq F 64 Q) body body')
    (hbytes : fundefBytes
        { frame := F, spillW := 64, qsaveB := Q, tbl := labelOffsets F 64 body' Q } body'
      = itemBytes items)
    (hok : ∀ it ∈ items, ItemOK it) (hbr : branchOK items 0 items = true) :
    decodeLprog (encodeLfundefBytes body) = expectedFrom items items := by
  have hP : Params.ofBody body
      = { frame := F, spillW := 64, qsaveB := Q, tbl := labelOffsets F 64 body' Q } := by
    simp only [Params.ofBody, hframe, hU64, hq, ite_true, labelOffsets_congr hcong]
  have hfrom := encodeFrom_congr
    { frame := F, spillW := 64, qsaveB := Q, tbl := labelOffsets F 64 body' Q } hcong 0
  rw [encodeLfundefBytes_eq body hsaves, hP, fundefBytes, hfrom]
  rw [fundefBytes] at hbytes
  rw [hbytes]
  exact decodeLprog_items items hok hbr

/-- The count-0 shift and the register copy are the same instruction to the
    body encoder. -/
theorem encEq_shl0 (f w q : Nat) (dn sn : String) (h0 : tagShiftCount "SHL:0" = 0)
    (hd : isGpName dn = true) (hs : isGpName sn = true) (hne : (dn == sn) = false)
    (hmov : encodeLopn f w (.Lopn [.reg dn] "MOV:64" [.reg sn]) q
      = encAluRRw 1 0x89 (gpNumU dn) (gpNumU sn)) :
    EncEq f w q ⟨0, .Lopn [.reg dn] "SHL:0:64" [.reg sn]⟩
      ⟨0, .Lopn [.reg dn] "MOV:64" [.reg sn]⟩ :=
  Or.inr ⟨_, _, _, _, _, _, rfl, rfl,
    (encodeLopn_shl0 f w q dn sn h0 hd hs hne).trans hmov.symm⟩

/-- Relate two literal bodies that differ in count-0 shifts only. -/
macro "body_congr" h0:term : tactic =>
  `(tactic| repeat' (first
    | exact List.Forall₂.nil
    | refine List.Forall₂.cons ?_ ?_
    | exact Or.inl rfl
    | exact encEq_shl0 _ _ _ _ _ $h0 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)))

/-- The program the binary logical loops decode to, around the decoded limb
    operation `mid`: branch targets are instruction indices, `20` the loop head
    and `32 + mid.length` the first instruction after the loop. -/
def binDecoded (mid : List RInstr) : List RInstr :=
  [ .op (.lea "%rsp" "%rsp" "%rsp" 0 (-64))
  , .op (.storeMem "%rsp" 56 (.reg "%rdi")), .op (.storeMem "%rsp" 48 (.reg "%rsi"))
  , .op (.storeMem "%rsp" 40 (.reg "%rbx")), .op (.storeMem "%rsp" 32 (.reg "%rbp"))
  , .op (.storeMem "%rsp" 24 (.reg "%r12")), .op (.storeMem "%rsp" 16 (.reg "%r13"))
  , .op (.storeMem "%rsp" 8 (.reg "%r14")), .op (.storeMem "%rsp" 0 (.reg "%r15"))
  , .op (.mov "%r14" (.reg "%rsi"))
  , .op (.storeMem "%rsp" (-8) (.reg "%rdx")), .op (.storeMem "%rsp" (-16) (.reg "%rcx"))
  , .op (.loadMem "%rbx" "%rsp" 56), .op (.loadMem "%rcx" "%rsp" 48)
  , .op (.loadMem "%rsi" "%rsp" (-16))
  , .op (.mov "%rbx" (.reg "%rbx")), .op (.mov "%rax" (.imm 0))
  , .op (.mov "%rdi" (.reg "%rsi")), .op (.cmp "%rdi" (.imm 0))
  , .jcc 4 (32 + mid.length)
  , .op (.mov "%rsi" (.reg "%rax")), .op (.loadMem "%r14" "%rsp" 48)
  , .op (.loadMemIdx "%rbp" "%r14" "%rsi" 8), .op (.loadMem "%r14" "%rsp" (-8))
  , .op (.loadMemIdx "%r8" "%r14" "%rsi" 8) ] ++ mid ++
  [ .op (.mov "%rbx" (.reg "%rbx")), .op (.add "%rax" (.imm 1)), .op (.sub "%rdi" (.imm 1))
  , .op (.cmp "%rdi" (.reg "%rcx")), .op (.cmp "%rdi" (.reg "%rdx"))
  , .op (.cmp "%rdi" (.imm 0))
  , .jcc 5 20
  , .op (.loadMem "%rbx" "%rsp" 40), .op (.loadMem "%rbp" "%rsp" 32)
  , .op (.loadMem "%r12" "%rsp" 24), .op (.loadMem "%r13" "%rsp" 16)
  , .op (.loadMem "%r14" "%rsp" 8), .op (.loadMem "%r15" "%rsp" 0)
  , .op (.lea "%rsp" "%rsp" "%rsp" 0 64), .ret ]

/-- The decoded limb operation of the `and`/`xor` loops. -/
def andMidDecoded (mk : String → JOperand → JInstr 64) : List RInstr :=
  [ .op (.mov "%r9" (.reg "%rbp")), .op (mk "%r9" (.reg "%r8"))
  , .op (.mov "%rbp" (.reg "%r9")), .op (.loadMem "%r14" "%rsp" 56)
  , .op (.storeMemIdx "%r14" "%rsi" 8 (.reg "%rbp")) ]

/-- The decoded limb operation of the `ior` loop. -/
def iorMidDecoded : List RInstr :=
  [ .op (.mov "%r9" (.reg "%rbp")), .op (.xor_ "%r9" (.reg "%r8"))
  , .op (.mov "%r10" (.reg "%rbp")), .op (.and_ "%r10" (.reg "%r8"))
  , .op (.mov "%rbp" (.reg "%r9")), .op (.xor_ "%rbp" (.reg "%r10"))
  , .op (.mov "%r8" (.reg "%rbp")), .op (.loadMem "%r14" "%rsp" 56)
  , .op (.storeMemIdx "%r14" "%rsi" 8 (.reg "%r8")) ]

/-- **`mpn_and_n_loop_owned`.** The function bytes the encoder lays down for the
    `and` loop decode to `binDecoded`, given the frame size of the body and the
    count of the `"SHL:0"` tag, the two facts the kernel cannot evaluate. -/
theorem and_n_roundtrip
    (hframe : frameSize (binLoopBody (andMid "AND:64" "SHL:0:64") "SHL:0:64") = 64)
    (h0 : tagShiftCount "SHL:0" = 0) :
    decodeLprog (encodeLfundefBytes (binLoopBody (andMid "AND:64" "SHL:0:64") "SHL:0:64"))
      = some (binDecoded (andMidDecoded .and_)) := by
  have hmid := andMidItems_ok 0x21 .and_ (by decide) rfl
  rw [decodeLprog_fundef _ (binLoopBody (andMid "AND:64" "MOV:64") "MOV:64") 64 64
    (binItems (andMidItems 0x21 .and_) 62 (-62))
    (by decide +kernel) hframe (by decide +kernel) (by decide +kernel)
    (by simp only [binLoopBody, andMid, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil]
        body_congr h0)
    (by decide +kernel)
    (binItems_ok _ _ _ hmid (by decide) (by decide)) (by decide +kernel)]
  rfl

/-- **`mpn_xor_n_loop_owned`.** As `and_n_roundtrip`, at the `XOR:64` limb
    operation. -/
theorem xor_n_roundtrip
    (hframe : frameSize (binLoopBody (andMid "XOR:64" "SHL:0:64") "SHL:0:64") = 64)
    (h0 : tagShiftCount "SHL:0" = 0) :
    decodeLprog (encodeLfundefBytes (binLoopBody (andMid "XOR:64" "SHL:0:64") "SHL:0:64"))
      = some (binDecoded (andMidDecoded .xor_)) := by
  have hmid := andMidItems_ok 0x31 .xor_ (by decide) rfl
  rw [decodeLprog_fundef _ (binLoopBody (andMid "XOR:64" "MOV:64") "MOV:64") 64 64
    (binItems (andMidItems 0x31 .xor_) 62 (-62))
    (by decide +kernel) hframe (by decide +kernel) (by decide +kernel)
    (by simp only [binLoopBody, andMid, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil]
        body_congr h0)
    (by decide +kernel)
    (binItems_ok _ _ _ hmid (by decide) (by decide)) (by decide +kernel)]
  rfl

/-- **`mpn_ior_n_loop_owned`.** As `and_n_roundtrip`, at the nine-instruction
    limb operation `iorMid`. -/
theorem ior_n_roundtrip
    (hframe : frameSize (binLoopBody (iorMid "SHL:0:64") "SHL:0:64") = 64)
    (h0 : tagShiftCount "SHL:0" = 0) :
    decodeLprog (encodeLfundefBytes (binLoopBody (iorMid "SHL:0:64") "SHL:0:64"))
      = some (binDecoded iorMidDecoded) := by
  rw [decodeLprog_fundef _ (binLoopBody (iorMid "MOV:64") "MOV:64") 64 64
    (binItems iorMidItems 74 (-74))
    (by decide +kernel) hframe (by decide +kernel) (by decide +kernel)
    (by simp only [binLoopBody, iorMid, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil]
        body_congr h0)
    (by decide +kernel)
    (binItems_ok _ _ _ iorMidItems_ok (by decide) (by decide)) (by decide +kernel)]
  rfl

/-- The object `encodeLprogChecked` returns for a one-function program is the
    ELF wrapping of that function's `encodeLfundefBytes`, the byte string the
    round trips above decode. -/
theorem encodeLprogChecked_single {p : Lprog} {name : String} {f : Lfundef}
    {bs : List (BitVec 8)} (hp : p.lp_funcs = [(name, f)])
    (h : encodeLprogChecked p = some bs) :
    bs = ElfObject.buildElfObjectMulti
      [{ name := name, text := encodeLfundefBytes f.lfd_body }] := by
  rw [encodeLprogChecked_eq h, encodeLprog, hp]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
