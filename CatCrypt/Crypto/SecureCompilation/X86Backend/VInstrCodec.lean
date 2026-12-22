/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.VInstr
public import CatCrypt.Crypto.SecureCompilation.X86Backend.CryptoExtEncoder
public import CatCrypt.Crypto.SecureCompilation.X86Backend.SailX86BlockRoundtrip

/-!
# Byte encoder and decoder of the x86 vector instructions

`encodeV` gives the machine encoding of a `Jasmin.VInstr` and `decodeV` reads one instruction off
the front of a byte stream. `decodeV_encodeV` is the round trip, with any bytes after the
instruction, and `decodeV_length` states that a decoded instruction occupies at least one byte.

The parts, each with its decoder and round trip: the VEX prefix (`encVexP`, `decVexP`), the
register forms (`encReg`, `decReg`) over the opcode table `opCode`, the load addresses
(`addrTail`, `decAddr`), the moves (`decMove`) and the SHA-NI forms (`decSha`).

`encodeV` is `none` at an instruction that its bytes do not determine or that has no encoding
(`encodable`): an unused second source other than register 0, an unused immediate other than 0,
an address with a register outside the sixteen general ones, the index `%rsp` or a displacement
outside the signed 32-bit range.

## Main results

* `decodeV_encodeV`: decoding the bytes of an encodable instruction followed by any bytes gives
  the instruction and those bytes.
* `decodeV_length`: a successful decoding consumes at least one byte.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.VInstrCodec

open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.SailX86Decoder
open CatCrypt.Crypto.SecureCompilation.X86Backend.ScalarEncoder
open CatCrypt.Crypto.SecureCompilation.X86Backend.CryptoExt (vex2p1 vex3p2 encShaNI)

/-! ## 1. The VEX prefix -/

/-- The fields of a VEX prefix. `r`, `x`, `b` are the logical register-extension bits (the
    prefix holds their complements) and `vvvv` is the register number (the prefix holds
    `15 - vvvv`). The two-byte form has `map = 1` and `w = x = b = 0`. -/
structure VexP where
  /-- The opcode map: 1 for `0F`, 2 for `0F38`, 3 for `0F3A`. -/
  map : Nat
  /-- The mandatory prefix: 0 none, 1 `66`, 2 `F3`, 3 `F2`. -/
  pp : Nat
  /-- The operand-width bit. -/
  w : Nat
  /-- The vector-length bit. -/
  l : Nat
  /-- The extension of `ModRM.reg`. -/
  r : Nat
  /-- The extension of `SIB.index`. -/
  x : Nat
  /-- The extension of `ModRM.rm` or `SIB.base`. -/
  b : Nat
  /-- The register of the `vvvv` field. -/
  vvvv : Nat
  deriving DecidableEq, Repr

/-- The field ranges of a VEX prefix. -/
structure VexP.Valid (p : VexP) : Prop where
  map_lt : p.map < 32
  pp_lt : p.pp < 4
  w_lt : p.w < 2
  l_lt : p.l < 2
  r_lt : p.r < 2
  x_lt : p.x < 2
  b_lt : p.b < 2
  vvvv_lt : p.vvvv < 16

/-- The bytes of a VEX prefix: the two-byte form `C5` when it has all fields, else the
    three-byte form `C4`. -/
def encVexP (p : VexP) : List (BitVec 8) :=
  if p.map = 1 ∧ p.w = 0 ∧ p.x = 0 ∧ p.b = 0 then
    [0xc5#8, BitVec.ofNat 8 (vex2p1 p.r p.vvvv p.l p.pp)]
  else
    [0xc4#8, BitVec.ofNat 8 ((1 - p.r) * 128 + (1 - p.x) * 64 + (1 - p.b) * 32 + p.map),
      BitVec.ofNat 8 (vex3p2 p.w p.vvvv p.l p.pp)]

/-- Read a VEX prefix off the front of a byte stream. -/
def decVexP : List (BitVec 8) → Option (VexP × List (BitVec 8))
  | b0 :: b1 :: rest =>
      if b0 = 0xc5#8 then
        some (⟨1, b1.toNat % 4, 0, b1.toNat / 4 % 2, 1 - b1.toNat / 128, 0, 0,
          15 - b1.toNat / 8 % 16⟩, rest)
      else if b0 = 0xc4#8 then
        match rest with
        | b2 :: rest1 =>
            some (⟨b1.toNat % 32, b2.toNat % 4, b2.toNat / 128, b2.toNat / 4 % 2,
              1 - b1.toNat / 128, 1 - b1.toNat / 64 % 2, 1 - b1.toNat / 32 % 2,
              15 - b2.toNat / 8 % 16⟩, rest1)
        | [] => none
      else none
  | _ => none

/-- `n &&& 15` is the remainder modulo 16. -/
theorem land15 (n : Nat) : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4

/-- `decVexP` inverts `encVexP` on fields in range. -/
theorem decVexP_encVexP {p : VexP} (h : p.Valid) (rest : List (BitVec 8)) :
    decVexP (encVexP p ++ rest) = some (p, rest) := by
  obtain ⟨map, pp, w, l, r, x, b, v⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  unfold encVexP
  split
  · next hc =>
    obtain ⟨(rfl : map = 1), (rfl : w = 0), (rfl : x = 0), (rfl : b = 0)⟩ := hc
    simp [decVexP, vex2p1, land15]
    omega
  · simp [decVexP, vex3p2, land15]
    omega

/-! ## 2. The opcode table of the register forms -/

/-- The operand form of a VEX register instruction. -/
inductive VForm where
  /-- Destination `ModRM.reg`, first source `vvvv`, second source `ModRM.rm`. -/
  | nds
  /-- Destination `ModRM.reg`, source `ModRM.rm`, `vvvv` unused (all ones in the prefix). -/
  | unary
  /-- Destination `vvvv`, source `ModRM.rm`, opcode extension `ext` in `ModRM.reg`. -/
  | ndd (ext : Fin 8)
  deriving DecidableEq, Repr

/-- The encoding of a VEX operation: prefix fields, opcode byte, operand form and whether an
    immediate byte follows. -/
structure VCode where
  /-- The opcode map. -/
  map : Nat
  /-- The operand-width bit. -/
  w : Nat
  /-- The opcode byte. -/
  opc : Nat
  /-- The operand form. -/
  form : VForm
  /-- Whether an immediate byte follows the `ModRM` byte. -/
  hasImm : Bool
  deriving DecidableEq, Repr

/-- The encoding of each operation (Intel SDM Vol. 2). The mandatory prefix is `66` for
    every operation; `w` is 0 where the SDM ignores it. -/
def opCode : VOp → VCode
  | .vpxor => ⟨1, 0, 0xef, .nds, false⟩
  | .vpand => ⟨1, 0, 0xdb, .nds, false⟩
  | .vpor => ⟨1, 0, 0xeb, .nds, false⟩
  | .vpandn => ⟨1, 0, 0xdf, .nds, false⟩
  | .vpaddd => ⟨1, 0, 0xfe, .nds, false⟩
  | .vpaddq => ⟨1, 0, 0xd4, .nds, false⟩
  | .vpsubd => ⟨1, 0, 0xfa, .nds, false⟩
  | .vpsubq => ⟨1, 0, 0xfb, .nds, false⟩
  | .vpslld => ⟨1, 0, 0x72, .ndd 6, true⟩
  | .vpsrld => ⟨1, 0, 0x72, .ndd 2, true⟩
  | .vpsllq => ⟨1, 0, 0x73, .ndd 6, true⟩
  | .vpsrlq => ⟨1, 0, 0x73, .ndd 2, true⟩
  | .vpslldq => ⟨1, 0, 0x73, .ndd 7, true⟩
  | .vpsrldq => ⟨1, 0, 0x73, .ndd 3, true⟩
  | .vpshufb => ⟨2, 0, 0x00, .nds, false⟩
  | .vpshufd => ⟨1, 0, 0x70, .unary, true⟩
  | .vpunpckldq => ⟨1, 0, 0x62, .nds, false⟩
  | .vpunpckhdq => ⟨1, 0, 0x6a, .nds, false⟩
  | .vpunpcklqdq => ⟨1, 0, 0x6c, .nds, false⟩
  | .vpunpckhqdq => ⟨1, 0, 0x6d, .nds, false⟩
  | .vpalignr => ⟨3, 0, 0x0f, .nds, true⟩
  | .vpblendw => ⟨3, 0, 0x0e, .nds, true⟩
  | .vaesenc => ⟨2, 0, 0xdc, .nds, false⟩
  | .vaesenclast => ⟨2, 0, 0xdd, .nds, false⟩
  | .vaeskeygenassist => ⟨3, 0, 0xdf, .unary, true⟩
  | .vpclmulqdq => ⟨3, 0, 0x44, .nds, true⟩
  | .vgf2p8mulb => ⟨2, 0, 0xcf, .nds, false⟩
  | .vgf2p8affineqb => ⟨3, 1, 0xce, .nds, true⟩
  | .vperm2i128 => ⟨3, 0, 0x46, .nds, true⟩

/-- The VEX operations. -/
def allOps : List VOp :=
  [.vpxor, .vpand, .vpor, .vpandn, .vpaddd, .vpaddq, .vpsubd, .vpsubq, .vpslld, .vpsrld,
    .vpsllq, .vpsrlq, .vpslldq, .vpsrldq, .vpshufb, .vpshufd, .vpunpckldq, .vpunpckhdq,
    .vpunpcklqdq, .vpunpckhqdq, .vpalignr, .vpblendw, .vaesenc, .vaesenclast,
    .vaeskeygenassist, .vpclmulqdq, .vgf2p8mulb, .vgf2p8affineqb, .vperm2i128]

theorem mem_allOps (op : VOp) : op ∈ allOps := by
  cases op <;> decide

/-- Whether the encoding `c` is that of an instruction with prefix `p`, opcode byte `opc` and
    `ModRM.reg` register `reg`. The unused `vvvv` of a `unary` form and the opcode extension of
    an `ndd` form are compared. -/
def VCode.covers (c : VCode) (p : VexP) (opc reg : Nat) : Bool :=
  c.map == p.map && 1 == p.pp && c.w == p.w && c.opc == opc &&
    match c.form with
    | .nds => true
    | .unary => p.vvvv == 0
    | .ndd ext => ext.val == reg

/-- Whether some prefix, opcode byte and `ModRM.reg` register are covered by both encodings. -/
def VCode.overlaps (c c' : VCode) : Bool :=
  c.map == c'.map && c.w == c'.w && c.opc == c'.opc &&
    match c.form, c'.form with
    | .ndd e, .ndd e' => e == e'
    | _, _ => true

/-- The operation of a prefix, an opcode byte and a `ModRM.reg` register. -/
def opOf? (p : VexP) (opc reg : Nat) : Option VOp :=
  allOps.find? fun op => (opCode op).covers p opc reg

/-- The encodings of two operations overlap only when the operations are equal. -/
theorem eq_of_overlaps :
    ∀ o ∈ allOps, ∀ o' ∈ allOps, (opCode o).overlaps (opCode o') = true → o = o' := by
  decide +kernel

/-- Encodings that cover the same fields overlap. -/
theorem VCode.overlaps_of_covers {c c' : VCode} {p : VexP} {opc reg : Nat}
    (h : c.covers p opc reg = true) (h' : c'.covers p opc reg = true) :
    c.overlaps c' = true := by
  obtain ⟨m, w, o, f, i⟩ := c
  obtain ⟨m', w', o', f', i'⟩ := c'
  cases f <;> cases f' <;> simp_all [VCode.covers, VCode.overlaps]
  omega

/-- The operation is recovered from any fields its encoding covers. -/
theorem opOf?_of_covers {op : VOp} {p : VexP} {opc reg : Nat}
    (h : (opCode op).covers p opc reg = true) : opOf? p opc reg = some op := by
  unfold opOf?
  cases hf : allOps.find? fun op => (opCode op).covers p opc reg with
  | none => simpa [h] using List.find?_eq_none.mp hf op (mem_allOps op)
  | some o =>
    have ho := List.find?_some hf
    rw [eq_of_overlaps o (mem_allOps o) op (mem_allOps op) (VCode.overlaps_of_covers ho h)]

/-! ## 3. Registers and lengths -/

/-- The vector register with extension bit `hi` and three-bit field `lo`. -/
def vreg (hi lo : Nat) : Fin 16 := Fin.ofNat 16 (hi * 8 + lo)

theorem vreg_split (d : Fin 16) : vreg (d.val / 8) (d.val &&& 7) = d := by
  revert d
  decide

theorem ofNat_val (d : Fin 16) : Fin.ofNat 16 d.val = d := by
  ext
  simp

/-- The `VEX.L` bit of a vector length. -/
def lBit : VLen → Nat
  | .l128 => 0
  | .l256 => 1

/-- The vector length of a `VEX.L` bit. -/
def lenOf (l : Nat) : VLen := if l = 0 then .l128 else .l256

theorem lenOf_lBit (len : VLen) : lenOf (lBit len) = len := by
  cases len <;> rfl

theorem lBit_lt (len : VLen) : lBit len < 2 := by
  cases len <;> decide

/-! ## 4. The register forms -/

/-- The register numbers of `ModRM.reg`, `vvvv` and `ModRM.rm` for an operand form. -/
def VForm.fields (f : VForm) (d s1 s2 : Fin 16) : Nat × Nat × Nat :=
  match f with
  | .nds => (d.val, s1.val, s2.val)
  | .unary => (d.val, 0, s1.val)
  | .ndd ext => (ext.val, d.val, s1.val)

/-- The bytes of a register-direct VEX instruction with mandatory prefix `66`, up to the
    immediate: prefix, opcode byte and `ModRM` byte. -/
def regBytes (map w l opc reg vvvv rm : Nat) : List (BitVec 8) :=
  encVexP ⟨map, 1, w, l, reg / 8, 0, rm / 8, vvvv⟩ ++
    [BitVec.ofNat 8 opc, BitVec.ofNat 8 (modRMReg reg rm)]

/-- The bytes of a VEX register instruction. -/
def encReg (op : VOp) (len : VLen) (d s1 s2 : Fin 16) (imm : BitVec 8) : List (BitVec 8) :=
  let c := opCode op
  let f := c.form.fields d s1 s2
  regBytes c.map c.w (lBit len) c.opc f.1 f.2.1 f.2.2 ++ if c.hasImm then [imm] else []

/-- The instruction of an operation, a length, the immediate and the register fields. -/
def ofFields (op : VOp) (len : VLen) (reg vvvv rm : Fin 16) (imm : BitVec 8) : VInstr :=
  match (opCode op).form with
  | .nds => .vex op len reg vvvv rm imm
  | .unary => .vex op len reg rm 0 imm
  | .ndd _ => .vex op len vvvv rm 0 imm

/-- The immediate byte, when there is one; the immediate is 0 otherwise. -/
def readImm : Bool → List (BitVec 8) → Option (BitVec 8 × List (BitVec 8))
  | false, bs => some (0, bs)
  | true, i :: r => some (i, r)
  | true, [] => none

/-- Decode a register-direct VEX instruction after its prefix `p` and opcode byte `opc`. -/
def decReg (p : VexP) (opc : Nat) : List (BitVec 8) → Option (VInstr × List (BitVec 8))
  | m :: rest =>
      if modField m = 3 ∧ p.x = 0 then
        (opOf? p opc (p.r * 8 + regField m)).bind fun op =>
          if op.validAt (lenOf p.l) then
            (readImm (opCode op).hasImm rest).map fun q =>
              (ofFields op (lenOf p.l) (vreg p.r (regField m)) (Fin.ofNat 16 p.vvvv)
                (vreg p.b (rmField m)) q.1, q.2)
          else none
      else none
  | [] => none

/-- Whether a register form is determined by its bytes: the operation has an encoding at the
    length, an unused second source is register 0 and an unused immediate is 0. -/
def regOk (op : VOp) (len : VLen) (s2 : Fin 16) (imm : BitVec 8) : Bool :=
  op.validAt len && ((opCode op).form == .nds || s2 == 0) && ((opCode op).hasImm || imm == 0)

theorem readImm_append (h : Bool) (imm : BitVec 8) (rest : List (BitVec 8))
    (hi : (h || imm == 0) = true) :
    readImm h ((if h then [imm] else []) ++ rest) = some (imm, rest) := by
  cases h <;> simp_all [readImm]

/-- The opcode bytes of the table are bytes other than those of `VZEROUPPER` and of the
    moves, and the prefix fields are in range. -/
theorem opCode_range (op : VOp) : (opCode op).opc < 256 ∧ (opCode op).opc ≠ 0x77 ∧
    (opCode op).opc ≠ 0x6f ∧ (opCode op).map < 32 ∧ (opCode op).w < 2 := by
  cases op <;> decide

/-- `decReg` inverts the bytes after the opcode byte of a register form. -/
theorem decReg_encReg (op : VOp) (len : VLen) (d s1 s2 : Fin 16) (imm : BitVec 8)
    (h : regOk op len s2 imm = true) (rest : List (BitVec 8)) :
    let c := opCode op
    let f := c.form.fields d s1 s2
    decReg ⟨c.map, 1, c.w, lBit len, f.1 / 8, 0, f.2.2 / 8, f.2.1⟩ c.opc
        (BitVec.ofNat 8 (modRMReg f.1 f.2.2) :: ((if c.hasImm then [imm] else []) ++ rest))
      = some (.vex op len d s1 s2 imm, rest) := by
  intro c f
  simp only [regOk, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hs⟩, hi⟩ := h
  have hreg : f.1 / 8 * 8 + (f.1 &&& 7) = f.1 := by
    rw [Nat.and_two_pow_sub_one_eq_mod f.1 3]
    omega
  have hcov : c.covers ⟨c.map, 1, c.w, lBit len, f.1 / 8, 0, f.2.2 / 8, f.2.1⟩ c.opc f.1
      = true := by
    simp only [VCode.covers, f]
    cases c.form <;> simp [VForm.fields]
  have hof : ofFields op len (vreg (f.1 / 8) (f.1 &&& 7)) (Fin.ofNat 16 f.2.1)
      (vreg (f.2.2 / 8) (f.2.2 &&& 7)) imm = .vex op len d s1 s2 imm := by
    simp only [ofFields, f, c]
    cases hc : (opCode op).form <;> simp_all [VForm.fields, vreg_split]
  simp only [decReg, modField_modRMReg, regField_modRMReg, rmField_modRMReg, hreg,
    opOf?_of_covers hcov, lenOf_lBit, hv, Option.bind_some, and_self, ite_true]
  rw [readImm_append _ _ _ hi, Option.map_some, hof]

/-! ## 5. The loads -/

/-- The `ModRM.mod` field of a scaled-index operand: 0 without displacement, 1 with a signed
    byte, 2 with four bytes. A base whose low three bits are 101 has no form without
    displacement. -/
def sibMod (base : Nat) (off : Int) : Nat :=
  if off = 0 ∧ base &&& 7 ≠ 5 then 0 else if dispOk off then 1 else 2

/-- The displacement bytes at a `ModRM.mod` field. -/
def dispBytes (md : Nat) (off : Int) : List (BitVec 8) :=
  if md = 0 then [] else if md = 1 then [disp8 off] else disp32LE off

/-- The bytes after the opcode of an instruction with the operand `[base + scale·index + off]`:
    `ModRM`, `SIB` and displacement. -/
def sibTail (reg base index scale : Nat) (off : Int) : List (BitVec 8) :=
  BitVec.ofNat 8 (modRMMem (sibMod base off) reg 4) :: BitVec.ofNat 8 (sibByte scale index base) ::
    dispBytes (sibMod base off) off

/-- The tail is that of the indexed `LEA` of the scalar encoder. -/
theorem encLeaSib_eq_sibTail (dst base index scale : Nat) (off : Int) :
    encLeaSib dst base index scale off =
      [BitVec.ofNat 8 (rex 1 (bit dst 3) (bit index 3) (bit base 3)), 0x8d#8] ++
        sibTail dst base index scale off := by
  by_cases h0 : off = 0 <;> by_cases h5 : base &&& 7 = 5 <;>
    rcases Bool.eq_false_or_eq_true (dispOk off) with h8 | h8 <;>
    have h8' := h8 <;> simp only [dispOk, decide_eq_true_eq, decide_eq_false_iff_not] at h8' <;>
    simp [encLeaSib, sibTail, sibMod, dispBytes, modRMMem, h0, h5, h8, h8',
      show dispOk 0 = true by decide]

theorem sibMod_lt (base : Nat) (off : Int) : sibMod base off < 4 := by
  unfold sibMod
  split_ifs <;> decide

/-- The displacement is read back from its bytes. -/
theorem decodeDisp_dispBytes (base : Nat) (off : Int) (h : dispOk32 off = true)
    (rest : List (BitVec 8)) :
    decodeDisp (sibMod base off) (dispBytes (sibMod base off) off ++ rest) = some (off, rest) := by
  unfold sibMod
  split
  · next h0 => simp [dispBytes, decodeDisp, h0.1]
  · split
    · next h8 => simp [dispBytes, decodeDisp, sdisp8_disp8 off h8]
    · simpa [dispBytes] using decodeDisp_disp32LE off rest h

/-- `decodeMemTail` inverts `sibTail` for an index register other than `%rsp`. -/
theorem decodeMemTail_sibDisp (reg base index scale : Nat) (off : Int) (hx : index < 16)
    (hx4 : index ≠ 4) (hs : scaleOk scale = true) (h : dispOk32 off = true)
    (rest : List (BitVec 8)) :
    decodeMemTail (index / 8) (sibTail reg base index scale off ++ rest)
      = some (reg &&& 7, base &&& 7, some (index, scale), off, rest) := by
  have hm := sibMod_lt base off
  have hm3 : sibMod base off ≠ 3 := by grind [sibMod]
  have hm5 : ¬ (sibMod base off = 0 ∧ base &&& 7 = 5) := by grind [sibMod]
  have hi : index &&& 7 = index % 8 := Nat.and_two_pow_sub_one_eq_mod index 3
  have hid : index / 8 * 8 + index % 8 = index := by omega
  simp [sibTail, decodeMemTail, sibByte_eq_modRMMem, modField_modRMMem _ _ _ hm,
    rmField_modRMMem, regField_modRMMem, modField_modRMMem _ _ _ (sibScale_lt_four scale), hm3,
    hm5, hi, hid, two_pow_sibScale scale hs, decodeDisp_dispBytes base off h]
  omega

/-- The prefix fields of a register form are in range. -/
theorem encReg_valid (op : VOp) (len : VLen) (d s1 s2 : Fin 16) :
    let c := opCode op
    let f := c.form.fields d s1 s2
    VexP.Valid ⟨c.map, 1, c.w, lBit len, f.1 / 8, 0, f.2.2 / 8, f.2.1⟩ := by
  intro c f
  have hc := opCode_range op
  have hf : f.1 < 16 ∧ f.2.1 < 16 ∧ f.2.2 < 16 := by
    simp only [f]
    cases c.form <;> simp [VForm.fields]
    omega
  exact ⟨hc.2.2.2.1, by simp, hc.2.2.2.2, lBit_lt len, by grind, by simp, by grind, hf.2.1⟩

/-! ## 6. The moves -/

/-- Whether a load address has an encoding that determines it: its registers are among the
    sixteen general registers, the index is not `%rsp` and the displacement is a signed
    32-bit value. -/
def addrOk : VAddr → Bool
  | .baseDisp b off => (gpNum? b).isSome && dispOk32 off
  | .baseIdx b i off =>
      (gpNum? b).isSome && (gpNum? i).isSome && gpNum i != 4 && dispOk32 off

/-- The register-extension bit of the index of a load address. -/
def addrX : VAddr → Nat
  | .baseDisp _ _ => 0
  | .baseIdx _ i _ => gpNum i / 8

/-- The bytes after the opcode byte of a load into the register `reg`. -/
def addrTail (reg : Nat) : VAddr → List (BitVec 8)
  | .baseDisp b off => memTail reg (gpNum b) off
  | .baseIdx b i off => sibTail reg (gpNum b) (gpNum i) 8 off

/-- Read a load address with the extension bits `x` of the index and `b` of the base; the
    first component is the `ModRM.reg` field. An index has scale 8. -/
def decAddr (x b : Nat) (bs : List (BitVec 8)) : Option (Nat × VAddr × List (BitVec 8)) :=
  match decodeMemTail x bs with
  | some (rf, bl, none, off, r) => some (rf, .baseDisp (regName (b * 8 + bl)) off, r)
  | some (rf, bl, some (i, sc), off, r) =>
      if sc = 8 then some (rf, .baseIdx (regName (b * 8 + bl)) (regName i) off, r) else none
  | none => none

/-- A general register name is recovered from its extension bit and three-bit field. -/
theorem regName_fields (r : String) (h : (gpNum? r).isSome = true) :
    regName (gpNum r / 8 * 8 + (gpNum r &&& 7)) = r := by
  have hr := regName_gpNum r (mem_gpNames_of_gpNum?_isSome r h)
  have hs : gpNum r / 8 * 8 + (gpNum r &&& 7) = gpNum r := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3]
    omega
  rw [hs, hr]

/-- `decAddr` inverts `addrTail` on the addresses that have an encoding. -/
theorem decAddr_addrTail (reg : Nat) (a : VAddr) (h : addrOk a = true)
    (rest : List (BitVec 8)) :
    decAddr (addrX a) (gpNum a.base / 8) (addrTail reg a ++ rest)
      = some (reg &&& 7, a, rest) := by
  cases a with
  | baseDisp b off =>
    simp only [addrOk, Bool.and_eq_true] at h
    simp [decAddr, addrX, addrTail, VAddr.base, decodeMemTail_memTail32 _ _ _ _ h.2,
      regName_fields b h.1]
  | baseIdx b i off =>
    simp only [addrOk, Bool.and_eq_true, bne_iff_ne] at h
    simp [decAddr, addrX, addrTail, VAddr.base, regName_fields b h.1.1.1,
      decodeMemTail_sibDisp _ _ _ 8 off (gpNum_lt_16 i) h.1.2 (by decide) h.2,
      regName_gpNum i (mem_gpNames_of_gpNum?_isSome i h.1.1.2)]

/-- The extension bit of the index of a load address is below 2. -/
theorem addrX_lt (a : VAddr) : addrX a < 2 := by
  cases a with
  | baseDisp b off => simp [addrX]
  | baseIdx b i off =>
    have := gpNum_lt_16 i
    simp only [addrX]
    omega

/-- The prefix of a move: `66` for the aligned form, `F3` for the unaligned one. -/
def movP (al : Bool) (len : VLen) (r x b : Nat) : VexP :=
  ⟨1, if al then 1 else 2, 0, lBit len, r, x, b, 0⟩

theorem movP_valid (al : Bool) (len : VLen) {r x b : Nat} (hr : r < 2) (hx : x < 2)
    (hb : b < 2) : (movP al len r x b).Valid :=
  ⟨by simp [movP], by cases al <;> simp [movP], by simp [movP], lBit_lt len, hr, hx, hb,
    by simp [movP]⟩

/-- Decode a move after its prefix `p` and the opcode byte `6F`: a load at a memory operand, a
    register move at a register operand with prefix `66`. -/
def decMove (p : VexP) : List (BitVec 8) → Option (VInstr × List (BitVec 8))
  | m :: rest =>
      if p.map = 1 ∧ p.w = 0 ∧ p.vvvv = 0 ∧ (p.pp = 1 ∨ p.pp = 2) then
        if modField m = 3 then
          if p.pp = 1 ∧ p.x = 0 then
            some (.vmov (lenOf p.l) (vreg p.r (regField m)) (vreg p.b (rmField m)), rest)
          else none
        else
          (decAddr p.x p.b (m :: rest)).map fun q =>
            (.vload (p.pp == 1) (lenOf p.l) (vreg p.r q.1) q.2.1, q.2.2)
      else none
  | [] => none

/-- `decMove` inverts the bytes after the opcode byte of a register move. -/
theorem decMove_vmov (len : VLen) (d s : Fin 16) (rest : List (BitVec 8)) :
    decMove (movP true len (d.val / 8) 0 (s.val / 8))
        (BitVec.ofNat 8 (modRMReg d.val s.val) :: rest)
      = some (.vmov len d s, rest) := by
  simp [decMove, movP, modField_modRMReg, regField_modRMReg, rmField_modRMReg, lenOf_lBit,
    vreg_split]

/-- The bytes of a load address start with a `ModRM` byte of a memory operand. -/
theorem addrTail_head (reg : Nat) (a : VAddr) :
    ∃ m ts, addrTail reg a = m :: ts ∧ modField m ≠ 3 := by
  cases a with
  | baseDisp b off => exact memTail_head reg (gpNum b) off
  | baseIdx b i off =>
    refine ⟨_, _, rfl, ?_⟩
    rw [modField_modRMMem _ _ _ (sibMod_lt _ _)]
    grind [sibMod]

/-- `decMove` inverts the bytes after the opcode byte of a load. -/
theorem decMove_vload (al : Bool) (len : VLen) (d : Fin 16) (a : VAddr) (h : addrOk a = true)
    (rest : List (BitVec 8)) :
    decMove (movP al len (d.val / 8) (addrX a) (gpNum a.base / 8)) (addrTail d.val a ++ rest)
      = some (.vload al len d a, rest) := by
  have hd := decAddr_addrTail d.val a h rest
  obtain ⟨m, ts, hm, h3⟩ := addrTail_head d.val a
  rw [hm, List.cons_append] at hd ⊢
  cases al <;> simp [decMove, movP, h3, hd, lenOf_lBit, vreg_split]

/-! ## 7. The SHA-NI forms -/

/-- The third opcode byte of a SHA-NI operation. -/
def shaOpc : ShaOp → Nat
  | .rnds2 => 0xcb
  | .msg1 => 0xcc
  | .msg2 => 0xcd

/-- The SHA-NI operation of a third opcode byte. -/
def shaOf? (b : BitVec 8) : Option ShaOp :=
  if b = 0xcb#8 then some .rnds2
  else if b = 0xcc#8 then some .msg1
  else if b = 0xcd#8 then some .msg2
  else none

/-- Decode a SHA-NI instruction after its optional `REX` byte, with the extension bits `r` of
    `ModRM.reg` and `b` of `ModRM.rm`. -/
def decShaTail (r b : Nat) : List (BitVec 8) → Option (VInstr × List (BitVec 8))
  | o0 :: o1 :: o2 :: m :: rest =>
      if o0 = 0x0f#8 ∧ o1 = 0x38#8 ∧ modField m = 3 then
        (shaOf? o2).map fun op => (.sha op (vreg r (regField m)) (vreg b (rmField m)), rest)
      else none
  | _ => none

/-- Decode a SHA-NI instruction. A `REX` byte is read when its `W` and `X` bits are 0. -/
def decSha : List (BitVec 8) → Option (VInstr × List (BitVec 8))
  | b0 :: rest =>
      if isRex b0 ∧ rexW b0 = 0 ∧ rexX b0 = 0 then decShaTail (rexR b0) (rexB b0) rest
      else decShaTail 0 0 (b0 :: rest)
  | [] => none

theorem shaOf?_shaOpc (op : ShaOp) : shaOf? (BitVec.ofNat 8 (shaOpc op)) = some op := by
  cases op <;> decide

/-- `decShaTail` inverts the opcode bytes and the `ModRM` byte of a SHA-NI instruction. -/
theorem decShaTail_bytes (op : ShaOp) (d s : Fin 16) (rest : List (BitVec 8)) :
    decShaTail (d.val / 8) (s.val / 8)
        (0x0f#8 :: 0x38#8 :: BitVec.ofNat 8 (shaOpc op) ::
          BitVec.ofNat 8 (modRMReg d.val s.val) :: rest)
      = some (.sha op d s, rest) := by
  simp [decShaTail, modField_modRMReg, regField_modRMReg, rmField_modRMReg, shaOf?_shaOpc,
    vreg_split]

/-- The fields of a `REX` byte with `W = X = 0`. -/
theorem rex0_fields (r b : Fin 2) :
    let e := BitVec.ofNat 8 (CryptoExt.rex 0 r.val 0 b.val)
    isRex e = true ∧ rexW e = 0 ∧ rexX e = 0 ∧ rexR e = r.val ∧ rexB e = b.val := by
  revert r b
  decide

/-- The bytes of a SHA-NI instruction: a `REX` byte when a register number is at least 8, the
    opcode bytes and the `ModRM` byte. -/
theorem encShaNI_eq (op : ShaOp) (d s : Fin 16) :
    encShaNI (shaOpc op) d.val s.val =
      (if d.val / 8 = 0 ∧ s.val / 8 = 0 then []
        else [BitVec.ofNat 8 (CryptoExt.rex 0 (d.val / 8) 0 (s.val / 8))]) ++
      [0x0f#8, 0x38#8, BitVec.ofNat 8 (shaOpc op), BitVec.ofNat 8 (modRMReg d.val s.val)] := by
  have hb : ∀ n : Fin 16, CryptoExt.bit n.val 3 = n.val / 8 := by decide
  have hm : CryptoExt.modRMReg d.val s.val = modRMReg d.val s.val := by
    simp [CryptoExt.modRMReg, modRMReg]
  simp only [encShaNI, hb, hm]
  split <;> simp

/-- `decSha` inverts `encShaNI` at the three operations. -/
theorem decSha_encShaNI (op : ShaOp) (d s : Fin 16) (rest : List (BitVec 8)) :
    decSha (encShaNI (shaOpc op) d.val s.val ++ rest) = some (.sha op d s, rest) := by
  have ht := decShaTail_bytes op d s rest
  rw [encShaNI_eq]
  split
  · next h =>
    rw [h.1, h.2] at ht
    simpa [decSha, show isRex 0x0f#8 = false by decide] using ht
  · have hr := rex0_fields ⟨d.val / 8, by omega⟩ ⟨s.val / 8, by omega⟩
    simp only at hr
    simpa [decSha, hr] using ht

/-! ## 8. The instructions -/

/-- Whether an instruction has an encoding that determines it. -/
def encodable : VInstr → Bool
  | .vex op len _ _ s2 imm => regOk op len s2 imm
  | .vload _ _ _ a => addrOk a
  | .vmov _ _ _ => true
  | .vzeroupper => true
  | .sha _ _ _ => true

/-- The bytes of an instruction, meaningful when it is `encodable`. -/
def encBytes : VInstr → List (BitVec 8)
  | .vex op len d s1 s2 imm => encReg op len d s1 s2 imm
  | .vload al len d a =>
      encVexP (movP al len (d.val / 8) (addrX a) (gpNum a.base / 8)) ++ 0x6f#8 :: addrTail d.val a
  | .vmov len d s =>
      encVexP (movP true len (d.val / 8) 0 (s.val / 8)) ++
        [0x6f#8, BitVec.ofNat 8 (modRMReg d.val s.val)]
  | .vzeroupper => encVexP ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ ++ [0x77#8]
  | .sha op d s => encShaNI (shaOpc op) d.val s.val

/-- The machine encoding of a vector instruction. -/
def encodeV (v : VInstr) : Option (List (BitVec 8)) :=
  if encodable v then some (encBytes v) else none

/-- Decode a VEX instruction after its prefix `p`. -/
def decVex (p : VexP) : List (BitVec 8) → Option (VInstr × List (BitVec 8))
  | o :: rest =>
      if o = 0x77#8 then
        if p = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ then some (.vzeroupper, rest) else none
      else if o = 0x6f#8 then decMove p rest
      else decReg p o.toNat rest
  | [] => none

/-- Decode one vector instruction off the front of a byte stream. -/
def decodeV (bs : List (BitVec 8)) : Option (VInstr × List (BitVec 8)) :=
  match decVexP bs with
  | some (p, r) => decVex p r
  | none => decSha bs

/-- Decoding the bytes of a prefix decodes what follows it. -/
theorem decodeV_encVexP {p : VexP} (h : p.Valid) (bs : List (BitVec 8)) :
    decodeV (encVexP p ++ bs) = decVex p bs := by
  simp [decodeV, decVexP_encVexP h]

/-- `decodeV` inverts the bytes of a register form. -/
theorem decodeV_encReg (op : VOp) (len : VLen) (d s1 s2 : Fin 16) (imm : BitVec 8)
    (h : regOk op len s2 imm = true) (rest : List (BitVec 8)) :
    decodeV (encReg op len d s1 s2 imm ++ rest) = some (.vex op len d s1 s2 imm, rest) := by
  obtain ⟨hlt, h77, h6f, -, -⟩ := opCode_range op
  have hn : (BitVec.ofNat 8 (opCode op).opc).toNat = (opCode op).opc := by
    simpa using hlt
  have h1 : BitVec.ofNat 8 (opCode op).opc ≠ 0x77#8 := by
    intro he
    exact h77 (by rw [← hn, he]; rfl)
  have h2 : BitVec.ofNat 8 (opCode op).opc ≠ 0x6f#8 := by
    intro he
    exact h6f (by rw [← hn, he]; rfl)
  have hd := decReg_encReg op len d s1 s2 imm h rest
  simp only at hd
  simp only [encReg, regBytes, List.append_assoc, decodeV_encVexP (encReg_valid op len d s1 s2),
    List.cons_append, List.nil_append, decVex, h1, h2, hn, ite_false, hd]

/-- `decodeV` inverts the bytes of a load. -/
theorem decodeV_vload (al : Bool) (len : VLen) (d : Fin 16) (a : VAddr) (h : addrOk a = true)
    (rest : List (BitVec 8)) :
    decodeV (encBytes (.vload al len d a) ++ rest) = some (.vload al len d a, rest) := by
  have hb := gpNum_lt_16 a.base
  have hv := movP_valid al len (show d.val / 8 < 2 by omega) (addrX_lt a)
    (show gpNum a.base / 8 < 2 by omega)
  simp [encBytes, decodeV_encVexP hv, decVex, decMove_vload al len d a h rest]

/-- `decodeV` inverts the bytes of a register move. -/
theorem decodeV_vmov (len : VLen) (d s : Fin 16) (rest : List (BitVec 8)) :
    decodeV (encBytes (.vmov len d s) ++ rest) = some (.vmov len d s, rest) := by
  have hv := movP_valid true len (show d.val / 8 < 2 by omega) (show 0 < 2 by decide)
    (show s.val / 8 < 2 by omega)
  simp [encBytes, decodeV_encVexP hv, decVex, decMove_vmov len d s rest]

/-- `decodeV` inverts the bytes of `VZEROUPPER`. -/
theorem decodeV_vzeroupper (rest : List (BitVec 8)) :
    decodeV (encBytes .vzeroupper ++ rest) = some (.vzeroupper, rest) := by
  have hv : VexP.Valid ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by constructor <;> decide
  simp [encBytes, decodeV_encVexP hv, decVex]

/-- The bytes of a SHA-NI instruction do not start with a VEX prefix. -/
theorem decVexP_encShaNI (op : ShaOp) (d s : Fin 16) (rest : List (BitVec 8)) :
    decVexP (encShaNI (shaOpc op) d.val s.val ++ rest) = none := by
  have hr : ∀ r b : Fin 2, BitVec.ofNat 8 (CryptoExt.rex 0 r.val 0 b.val) ≠ 0xc5#8 ∧
      BitVec.ofNat 8 (CryptoExt.rex 0 r.val 0 b.val) ≠ 0xc4#8 := by decide
  have h := hr ⟨d.val / 8, by omega⟩ ⟨s.val / 8, by omega⟩
  simp only at h
  rw [encShaNI_eq]
  split <;> simp [decVexP, h]

/-- `decodeV` inverts `encodeV`, and leaves the bytes that follow the instruction. -/
theorem decodeV_encodeV {v : VInstr} {bytes : List (BitVec 8)} (h : encodeV v = some bytes)
    (rest : List (BitVec 8)) : decodeV (bytes ++ rest) = some (v, rest) := by
  simp only [encodeV, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hv, rfl⟩ := h
  cases v with
  | vex op len d s1 s2 imm =>
    simp [encBytes, decodeV_encReg op len d s1 s2 imm hv]
  | vload al len d a =>
    simp [decodeV_vload al len d a hv]
  | vmov len d s =>
    simp [decodeV_vmov]
  | vzeroupper =>
    simp [decodeV_vzeroupper]
  | sha op d s =>
    simp [encBytes, decodeV, decVexP_encShaNI, decSha_encShaNI]

/-! ## 9. The decoder consumes bytes -/

theorem decVexP_length {bs r : List (BitVec 8)} {p : VexP} (h : decVexP bs = some (p, r)) :
    r.length < bs.length := by
  unfold decVexP at h
  grind

theorem decodeDisp_length {md : Nat} {bs r : List (BitVec 8)} {off : Int}
    (h : decodeDisp md bs = some (off, r)) : r.length ≤ bs.length := by
  unfold decodeDisp at h
  grind

/-- `decodeMemTail` consumes at least the `ModRM` byte. -/
theorem decodeMemTail_length {x : Nat} {bs : List (BitVec 8)}
    {t : Nat × Nat × Option (Nat × Nat) × Int × List (BitVec 8)}
    (h : decodeMemTail x bs = some t) : t.2.2.2.2.length < bs.length := by
  unfold decodeMemTail at h
  grind [→ decodeDisp_length, Option.map_eq_some_iff]

theorem decAddr_length {x b : Nat} {bs : List (BitVec 8)} {t : Nat × VAddr × List (BitVec 8)}
    (h : decAddr x b bs = some t) : t.2.2.length < bs.length := by
  unfold decAddr at h
  grind [→ decodeMemTail_length]

theorem decMove_length {p : VexP} {bs r : List (BitVec 8)} {v : VInstr}
    (h : decMove p bs = some (v, r)) : r.length < bs.length := by
  unfold decMove at h
  grind [→ decAddr_length, Option.map_eq_some_iff]

theorem readImm_length {b : Bool} {bs r : List (BitVec 8)} {i : BitVec 8}
    (h : readImm b bs = some (i, r)) : r.length ≤ bs.length := by
  unfold readImm at h
  grind

theorem decReg_length {p : VexP} {opc : Nat} {bs r : List (BitVec 8)} {v : VInstr}
    (h : decReg p opc bs = some (v, r)) : r.length < bs.length := by
  unfold decReg at h
  grind [→ readImm_length, Option.map_eq_some_iff, Option.bind_eq_some_iff]

theorem decVex_length {p : VexP} {bs r : List (BitVec 8)} {v : VInstr}
    (h : decVex p bs = some (v, r)) : r.length < bs.length := by
  unfold decVex at h
  grind [→ decMove_length, → decReg_length]

theorem decShaTail_length {r b : Nat} {bs rest : List (BitVec 8)} {v : VInstr}
    (h : decShaTail r b bs = some (v, rest)) : rest.length < bs.length := by
  unfold decShaTail at h
  grind [Option.map_eq_some_iff]

theorem decSha_length {bs r : List (BitVec 8)} {v : VInstr}
    (h : decSha bs = some (v, r)) : r.length < bs.length := by
  unfold decSha at h
  grind [→ decShaTail_length]

/-- A decoded instruction occupies at least one byte. -/
theorem decodeV_length {bs r : List (BitVec 8)} {v : VInstr} (h : decodeV bs = some (v, r)) :
    r.length < bs.length := by
  unfold decodeV at h
  grind [→ decVexP_length, → decVex_length, → decSha_length]

end CatCrypt.Crypto.SecureCompilation.X86Backend.VInstrCodec
