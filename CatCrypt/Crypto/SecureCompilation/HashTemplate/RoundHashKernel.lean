/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHashSha2
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.NarrowKernel
import all Init.Data.String.Modify

/-!
# The layout and the source-level meaning of a round-based hash kernel

The System V layout of the program of a `RoundHash` with `nMem` input array words, at most four
register words and `nOut` output words, and the reference function of the record on the source
values that the layout reads off an entry state. Words of a width `w` with `wideW w = 64` are held
zero extended in 64-bit slots.

## Main definitions

* `hashLayout`, `hashParams`, `hashIns`, `hashPol`, `hashClob`: the layout, the parameters, the
  store policy and the clobber set.
* `hashVal`: the narrow valuation of an entry state.
* `RoundHash.refVals`: the reference function on source values.
* `RoundHash.Fits`: the decidable condition on the records with a narrow kernel.
* `RoundHash.kernelData`, `RoundHash.accepts`: the data of the kernel and its acceptance check.
* `RoundHash.kernel`, `RoundHash.kernelAbi`: the linked functions of an accepted record.

## Main results

* `abiValOf_hashVal`: the layout reads the widening of `hashVal`.
* `RoundHash.refVals_read`: the reference function at the layout reading of an entry state.
* `RoundHash.refVals_kinds`: it is defined only on arguments of the kinds of the layout.
* `RoundHash.refVals_body`: it is the value of the program at `hashVal`.
* `RoundHash.kernelAbi_correct`: an accepted record gives a linked kernel that meets the
  specification of the record; `RoundHash.kernel_meets`, `RoundHash.kernel_linked` give the same
  at the clobber set `hashClob`.
* `sha2RoundHash_kernelAbi_correct`: the instance at the SHA-2 compression.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf wordsFn regArrCtxB)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.VIR.NarrowWords (mapVal wideW wideTy)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (phys gpOk)
open CatCrypt.Crypto.Hax (LinkedFn wordVal dec_wordVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (isResRegion)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (abiRegs)
open _root_.Hax (Value)

/-! ## 1. The layout -/

/-- The System V register of the integer argument numbered `i`. -/
def sysvArg (i : Nat) : String := ["%rdi", "%rsi", "%rdx", "%rcx", "%r8", "%r9"].getD i ""

/-- The upper-case name of `sysvArg i`. -/
def sysvPhys (i : Nat) : String := ["RDI", "RSI", "RDX", "RCX", "R8", "R9"].getD i ""

/-- The arguments of a hash kernel with `a` input array words, `n` register words and `m` output
    words: the output array, the register words from the last to the first, and the input
    array, in the System V argument registers. -/
def hashArgs (a n m : Nat) : List AbiArg :=
  ⟨"o", sysvArg 0, .words m⟩ ::
    ((List.range n).map (fun i => ⟨"x" ++ toString (n - 1 - i), sysvArg (i + 1), .scalar⟩) ++
      [⟨"s", sysvArg (n + 1), .words a⟩])

/-- **The layout of a hash kernel** at which the frame size of its code is read: the arguments
    `hashArgs a n m`, the result the `m` words at `%rdi`, and the stack words at the
    displacements from `-4096` to `-8`. -/
def hashLayout (a n m : Nat) : AbiLayout :=
  AbiLayout.mk (hashArgs a n m) [] (.words "%rdi" m) [] (-4096) (-8) [] []

/-- The typed parameters of a hash kernel. -/
def hashParams (a n m : Nat) : List (String × NFDialect.NfTy) :=
  (hashArgs a n m).map fun p => (p.name, match p.kind with
    | .words k => .arr k (.word 64)
    | .scalar => .word 64)

/-- The registers the code of a hash kernel may change: every general-purpose register other
    than the stack register. -/
def hashClob : List String :=
  ["%rax", "%rbx", "%rcx", "%rdx", "%rsi", "%rdi", "%rbp", "%r8", "%r9", "%r10", "%r11",
    "%r12", "%r13", "%r14", "%r15"]

/-- The store policy of a hash kernel: the red zone, and the out window of the `m` output
    words. -/
def hashPol (m : Nat) : StorePol := ⟨redZone, [("%rdi", 0, 8 * (m : Int))]⟩

/-- The parameters of the data of a hash kernel. -/
def hashIns (a n m : Nat) : List (String × ArgKind) :=
  (sysvPhys 0, .words m) ::
    ((List.range n).map (fun i => (sysvPhys (i + 1), .scalar)) ++ [(sysvPhys (n + 1), .words a)])

/-- The registers of the arguments are distinct. -/
theorem hashLayout_nodup (a m : Nat) {n : Nat} (hn : n ≤ 4) :
    ((hashLayout a n m).args.map (·.reg)).Nodup := by
  interval_cases n <;> simp [hashLayout, hashArgs, sysvArg, List.range_succ]

/-- The pointer regions are the output array and the input array. -/
theorem hashLayout_regions (a n m : Nat) :
    (hashLayout a n m).regions = [("%rdi", m), (sysvArg (n + 1), a)] := by
  simp [AbiLayout.regions, hashLayout, hashArgs, AbiArg.region, sysvArg, List.filterMap_map,
    Function.comp_def]

/-- The register of the input array is not that of the output array. -/
theorem sysvArg_succ_ne {n : Nat} (hn : n ≤ 4) : sysvArg (n + 1) ≠ "%rdi" := by
  interval_cases n <;> decide

/-- At most one region is not the result. -/
theorem hashLayout_ro (a n m : Nat) :
    ((hashLayout a n m).regions.filter fun p => !isResRegion (hashLayout a n m) p).length ≤ 1 := by
  rw [hashLayout_regions]
  simp only [List.filter_cons, isResRegion, hashLayout, beq_self_eq_true]
  split_ifs <;> simp_all

/-- The kinds of the parameters are those of the layout. -/
theorem hashParams_kinds (a n m : Nat) :
    (hashParams a n m).map (fun p => kindOfTy (VIR.CryptoToJasminCom.mapTy
      (CatCrypt.Crypto.Hax.NFToCat.catTy p.2))) = (hashLayout a n m).args.map (·.kind) := by
  rw [hashParams, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  rcases p with ⟨_, _, _ | _⟩ <;> rfl

/-- The upper-case names of the argument registers are those the back half reads. -/
theorem sysvArg_upper {i : Nat} (hi : i < 6) :
    ((sysvArg i).drop 1).copy.toUpper = sysvPhys i := by
  interval_cases i <;> simp [sysvArg, sysvPhys, String.toUpper, ← String.toList_inj]

/-- The parameters the back half reads off the layout are `hashIns`. -/
theorem layoutIns_hashLayout (a m : Nat) {n : Nat} (hn : n ≤ 4) :
    layoutIns (hashLayout a n m) = hashIns a n m := by
  have h := fun i (hi : i < 6) => sysvArg_upper hi
  interval_cases n <;>
    simp [layoutIns, hashLayout, hashArgs, hashIns, h, List.range_succ, Hax.insArrArgs]

/-- The argument registers of the layout are the machine registers of `hashIns`. -/
theorem hashLayout_phys (a m : Nat) {n : Nat} (hn : n ≤ 4) :
    (hashLayout a n m).args.map (fun p => (p.reg, p.kind)) =
      (hashIns a n m).map fun q => (phys q.1, q.2) := by
  have h : ∀ i < 6, phys (sysvPhys i) = sysvArg i := by decide
  interval_cases n <;> simp [hashLayout, hashArgs, hashIns, h, List.range_succ]

/-- The parameters of the data are general-purpose registers. -/
theorem hashIns_gpOk (a m : Nat) {n : Nat} (hn : n ≤ 4) :
    ∀ q ∈ hashIns a n m, gpOk q.1 = true := by
  have h : ∀ i < 6, gpOk (sysvPhys i) = true := by decide
  interval_cases n <;> simp [hashIns, h, List.range_succ]

/-! ## 2. The valuation of the layout -/

/-- The input context of a hash program. -/
abbrev hashCtxt (w a n m : Nat) : Ctxt jasminDialect :=
  .stackArr w a :: regsCtxt w n [.stackArr w m]

/-- The low `w` bits of 64-bit words. -/
def lowWords (w : Nat) {n : Nat} (f : Fin n → BitVec 64) : Fin n → BitVec w :=
  fun i => (f i).setWidth w

/-- The register words of an entry state. -/
def hashRegs (n : Nat) (sa : AState) : Fin n → BitVec 64 :=
  fun i => sa.regs (sysvArg (n - i.val))

/-- **The narrow valuation of an entry state**: the low `w` bits of the input array, of the
    register words and of the output array. -/
def hashVal (w a n m : Nat) (sa : AState) : Ctxt.Valuation (hashCtxt w a n m) :=
  .cons (lowWords w (wordsFn sa (sa.regs (sysvArg (n + 1))) a))
    (regsVal (Γ := [.stackArr w m]) (.cons (lowWords w (wordsFn sa (sa.regs "%rdi") m)) .nil) n
      (lowWords w (hashRegs n sa)))

/-- A 64-bit word below `2 ^ w` is the widening of its low `w` bits. -/
theorem widen_low {w : Nat} (hw : wideW w = 64) {x : BitVec 64} (h : x.toNat < 2 ^ w) :
    BitVec.setWidth (wideW w) (x.setWidth w) = hw.symm ▸ x := by
  generalize wideW w = k at hw
  subst hw
  simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt h, x.isLt]

/-- An array of 64-bit words below `2 ^ w` is the widening of its low `w` bits. -/
theorem widen_lowWords {w n : Nat} (hw : wideW w = 64) {f : Fin n → BitVec 64}
    (h : ∀ i, (f i).toNat < 2 ^ w) :
    (fun i => BitVec.setWidth (wideW w) (lowWords w f i)) = hw.symm ▸ f := by
  generalize wideW w = k at hw
  subst hw
  funext i
  simp [← BitVec.toNat_inj, lowWords, Nat.mod_eq_of_lt (h i), (f i).isLt]

/-- **The layout reads the widening of the narrow valuation** off every entry state whose words
    lie below `2 ^ w`. -/
theorem abiValOf_hashVal {w : Nat} (a m : Nat) {n : Nat} (hn : n ≤ 4) (hw : wideW w = 64)
    (sa : AState) (hO : ∀ i, (wordsFn sa (sa.regs "%rdi") m i).toNat < 2 ^ w)
    (hA : ∀ i, (wordsFn sa (sa.regs (sysvArg (n + 1))) a i).toNat < 2 ^ w)
    (hT : ∀ i, (hashRegs n sa i).toNat < 2 ^ w) :
    AbiValOf (hashLayout a n m) sa (mapVal (hashVal w a n m sa)) := by
  interval_cases n
  · exact
      { arg := fun v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl
        reg := fun v => by
          rcases v with _ | _ | ⟨⟨⟩⟩
        arr := fun v => by
          rcases v with _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hA⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hO⟩ }
  · exact
      { arg := fun v => by rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl
        reg := fun v => by
          rcases v with _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 0)⟩
        arr := fun v => by
          rcases v with _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hA⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hO⟩ }
  · exact
      { arg := fun v => by rcases v with _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rfl
        reg := fun v => by
          rcases v with _ | _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 0)⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 1)⟩
        arr := fun v => by
          rcases v with _ | _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hA⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hO⟩ }
  · exact
      { arg := fun v => by rcases v with _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rfl
        reg := fun v => by
          rcases v with _ | _ | _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 0)⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 1)⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 2)⟩
        arr := fun v => by
          rcases v with _ | _ | _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hA⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hO⟩ }
  · exact
      { arg := fun v => by rcases v with _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> rfl
        reg := fun v => by
          rcases v with _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 0)⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 1)⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 2)⟩
          · exact ⟨_, rfl, rfl, hw, widen_low hw (hT 3)⟩
        arr := fun v => by
          rcases v with _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hA⟩
          · exact ⟨_, rfl, rfl, hw, widen_lowWords hw hO⟩ }

/-! ## 3. The meaning on source values -/

/-- The register words of a list of source values of the arguments, in the order of the
    record. -/
def decRegs (n : Nat) (vals : List Value) : Option (Fin n → BitVec 64) :=
  if h : ∀ i : Fin n, (dec (.word 64) (vals.getD (n - i.val) (.int 0))).isSome = true then
    some fun i => (dec (.word 64) (vals.getD (n - i.val) (.int 0))).get (h i)
  else none

/-- **The reference function on source values** of the arguments `hashArgs`: the reference
    function of the record at the low bits of the input array and of the register words, where
    every word lies below `2 ^ w`. -/
def RoundHash.refVals (R : RoundHash) (vals : List Value) : Option (Fin R.nOut → BitVec R.w) :=
  if vals.length = R.nReg + 2 then
    (dec (.arr R.nOut (.word 64)) (vals.getD 0 (.int 0))).bind fun o =>
    (dec (.arr R.nMem (.word 64)) (vals.getD (R.nReg + 1) (.int 0))).bind fun s =>
    (decRegs R.nReg vals).bind fun t =>
      if (∀ i : Fin R.nOut, BitVec.toNat (o i) < 2 ^ R.w) ∧
          (∀ i : Fin R.nMem, BitVec.toNat (s i) < 2 ^ R.w) ∧
          ∀ i : Fin R.nReg, BitVec.toNat (t i) < 2 ^ R.w then
        some (R.ref (Fin.append (lowWords R.w s) (lowWords R.w t)))
      else none
  else none

/-- Source values that decode as the arguments have the kinds of the layout. -/
theorem kinds_of_dec {a n m : Nat} {vals : List Value} (hl : vals.length = n + 2)
    {o : Fin m → BitVec 64} (ho : dec (.arr m (.word 64)) (vals.getD 0 (.int 0)) = some o)
    {s : Fin a → BitVec 64}
    (hs : dec (.arr a (.word 64)) (vals.getD (n + 1) (.int 0)) = some s)
    {t : Fin n → BitVec 64} (ht : decRegs n vals = some t) :
    vals.map valKind = (hashLayout a n m).args.map (·.kind) := by
  have ho' := valKind_of_dec_arr ho
  have hs' := valKind_of_dec_arr hs
  have ht' : ∀ i < n, valKind (vals.getD (i + 1) (.int 0)) = .scalar := by
    intro i hi
    unfold decRegs at ht
    split at ht
    · rename_i h
      have hj := h ⟨n - 1 - i, by omega⟩
      rw [show n - (n - 1 - i) = i + 1 by omega] at hj
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hj
      exact valKind_of_dec_word hx
    · cases ht
  refine List.ext_getElem (by simp [hashLayout, hashArgs, hl]) fun i h1 h2 => ?_
  have hi : i < vals.length := by simpa using h1
  have hv : (vals.map valKind)[i] = valKind (vals.getD i (.int 0)) := by simp [hi]
  rw [hv]
  rcases i with _ | i
  · exact ho'
  · by_cases hin : i < n
    · rw [ht' i hin]
      simp [hashLayout, hashArgs, hin]
    · obtain rfl : i = n := by omega
      rw [hs']
      simp [hashLayout, hashArgs]

/-- The register words of the values the layout reads off an entry state. -/
theorem decRegs_read (a n m : Nat) (sa : AState) :
    decRegs n ((hashLayout a n m).args.map (·.read sa)) = some (hashRegs n sa) := by
  have h : ∀ i : Fin n, dec (.word 64)
      (((hashLayout a n m).args.map (·.read sa)).getD (n - i.val) (.int 0)) =
        some (hashRegs n sa i) := by
    intro i
    have hi := i.isLt
    rw [show n - i.val = (n - 1 - i.val) + 1 by omega]
    have hj : n - 1 - i.val < n := by omega
    have hr : ((hashLayout a n m).args.map (·.read sa)).getD (n - 1 - i.val + 1) (.int 0) =
        wordVal (sa.regs (sysvArg (n - 1 - i.val + 1))) := by
      simp [hashLayout, hashArgs, List.getElem?_append, hj, AbiArg.read, wordVal]
    rw [hr, dec_wordVal, hashRegs, show n - i.val = (n - 1 - i.val) + 1 by omega]
  have hs := fun i => Option.isSome_iff_exists.mpr ⟨_, h i⟩
  unfold decRegs
  rw [dite_eq_left hs]
  exact congrArg some (funext fun i => Option.get_of_eq_some _ (h i))

/-- The last value the layout reads is the input array. -/
theorem getD_read_last (a n m : Nat) (sa : AState) :
    ((hashLayout a n m).args.map (·.read sa)).getD (n + 1) (.int 0) =
      .array (wordsAt sa.mem (sa.regs (sysvArg (n + 1))) a) := by
  simp [hashLayout, hashArgs, AbiArg.read]

/-- **The reference function at the layout reading** of an entry state. -/
theorem RoundHash.refVals_read (R : RoundHash) (sa : AState) :
    R.refVals ((hashLayout R.nMem R.nReg R.nOut).args.map (·.read sa)) =
      if (∀ i, (wordsFn sa (sa.regs "%rdi") R.nOut i).toNat < 2 ^ R.w) ∧
          (∀ i, (wordsFn sa (sa.regs (sysvArg (R.nReg + 1))) R.nMem i).toNat < 2 ^ R.w) ∧
          ∀ i, (hashRegs R.nReg sa i).toNat < 2 ^ R.w then
        some (R.ref (Fin.append
          (lowWords R.w (wordsFn sa (sa.regs (sysvArg (R.nReg + 1))) R.nMem))
          (lowWords R.w (hashRegs R.nReg sa))))
      else none := by
  have hlen : ((hashLayout R.nMem R.nReg R.nOut).args.map (·.read sa)).length = R.nReg + 2 := by
    simp [hashLayout, hashArgs]
  have h0 : ((hashLayout R.nMem R.nReg R.nOut).args.map (·.read sa)).getD 0 (.int 0) =
      .array (wordsAt sa.mem (sa.regs "%rdi") R.nOut) := by rfl
  unfold refVals
  rw [ite_eq_left hlen, h0, getD_read_last, decRegs_read, X86Backend.LinkedFnCallee.dec_arr_wordsAt,
    X86Backend.LinkedFnCallee.dec_arr_wordsAt]
  rfl

/-- The reference function returns values only on arguments of the kinds of the layout. -/
theorem RoundHash.refVals_kinds (R : RoundHash) (vals : List Value)
    (r : Fin R.nOut → BitVec R.w) (h : R.refVals vals = some r) :
    vals.map valKind = (hashLayout R.nMem R.nReg R.nOut).args.map (·.kind) := by
  unfold refVals at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨o, ho, s, hs, t, ht, -⟩ := h
    exact kinds_of_dec (by assumption) ho hs ht
  · cases h

/-! ## 4. The kernel of a record -/

/-- **The records with a narrow kernel**: words held in 64-bit slots, at most four register
    words, and an output array that fits in the address space. -/
def RoundHash.Fits (R : RoundHash) : Prop :=
  wideW R.w = 64 ∧ R.nReg ≤ 4 ∧ 8 * R.nOut ≤ 2 ^ 64

instance (R : RoundHash) : Decidable R.Fits :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The widened context of a hash program holds registers and stack arrays only. -/
theorem hashCtxt_regArr (w a n m : Nat) :
    regArrCtxB ((hashCtxt w a n m).map wideTy) = true := by
  simp [regArrCtxB, hashCtxt, regsCtxt, wideTy, X86Backend.ExportCertEntry.JasminTy.regArrB]

/-- The regions of the layout are distinct. -/
theorem hashLayout_regions_nodup (a m : Nat) {n : Nat} (hn : n ≤ 4) :
    (hashLayout a n m).regions.Nodup := by
  have h := sysvArg_succ_ne hn
  rw [hashLayout_regions]
  grind

/-- **The reference function at the layout reading is the value of the program** at the narrow
    valuation of the entry state, whose widening the layout reads. -/
theorem RoundHash.refVals_body (R : RoundHash) (hf : R.Fits) (sa : AState)
    (r : Fin R.nOut → BitVec R.w)
    (h : R.refVals ((hashLayout R.nMem R.nReg R.nOut).args.map (·.read sa)) = some r) :
    ∃ V : Ctxt.Valuation R.inCtxt,
      AbiValOf (hashLayout R.nMem R.nReg R.nOut) sa (mapVal V) ∧ R.body.denote V = r := by
  rw [R.refVals_read] at h
  split at h
  · rename_i hr
    have hV := abiValOf_hashVal R.nMem R.nOut hf.2.1 hf.1 sa hr.1 hr.2.1 hr.2.2
    have hb : R.body.denote (hashVal R.w R.nMem R.nReg R.nOut sa) = r :=
      (R.body_value _ _ _).trans (Option.some.inj h)
    grind
  · grind

namespace RoundHash

/-- **The data of the narrow kernel of a record** at the symbol `name` and the frame size `F`,
    under the layout `redLayout (hashLayout R.nMem R.nReg R.nOut) F`. -/
def kernelData (R : RoundHash) (hf : R.Fits) (name : String) (F : Nat)
    (hF : F + redZone + 8 ≤ 2 ^ 64) : NarrowTemplateKernelData where
  name := name
  params := hashParams R.nMem R.nReg R.nOut
  Γ := R.inCtxt
  w := R.w
  hw := hf.1
  nOut := R.nOut
  body := R.body
  layout := redLayout (hashLayout R.nMem R.nReg R.nOut) F
  clob := hashClob
  frame := F
  pol := hashPol R.nOut
  outReg := "%rdi"
  ref := R.refVals
  regArr := hashCtxt_regArr R.w R.nMem R.nReg R.nOut
  ref_read sa r h := by
    obtain ⟨V, hV, hb⟩ := R.refVals_body hf sa r h
    exact ⟨V, abiValOf_redLayout hV, hb⟩
  ref_kinds := R.refVals_kinds
  kinds_eq := hashParams_kinds R.nMem R.nReg R.nOut
  arity := List.length_map _
  args_nodup := hashLayout_nodup R.nMem R.nOut hf.2.1
  pubWords := rfl
  result := rfl
  bounds := rfl
  regions_nodup := hashLayout_regions_nodup R.nMem R.nOut hf.2.1
  regions_ro := hashLayout_ro R.nMem R.nReg R.nOut
  frameHi := le_refl (-8 : Int)
  out_region := by
    change _ ∈ (hashLayout R.nMem R.nReg R.nOut).regions
    simp [hashLayout_regions]
  out_fit := hf.2.2
  wins := by simp [hashPol]
  result_regs := by
    simp [resultRegs, abiRegs, redLayout, hashLayout, hashArgs, sysvArg]
  frame_fit := redLayout_frame_fit hF

/-- **The acceptance check of a record**: `narrowFrameCheck` of its program at `hashLayout`,
    one evaluation of the back half and the level check of the widened program. -/
def accepts (R : RoundHash) (name : String) : Bool :=
  narrowFrameCheck (hashLayout R.nMem R.nReg R.nOut)
    (nfAbiNames name (hashLayout R.nMem R.nReg R.nOut)) (NFProg.ofCom R.body)
    (hashPol R.nOut) hashClob

/-- The frame size of the code of a record. -/
def frame (R : RoundHash) (name : String) : Nat :=
  codeFrame (hashLayout R.nMem R.nReg R.nOut)
    (nfAbiNames name (hashLayout R.nMem R.nReg R.nOut)) (NFProg.ofCom R.body)

variable {R : RoundHash} {name : String}

/-- The frame of the code of an accepted record fits with its red zone. -/
theorem frame_fit (h : R.accepts name = true) : R.frame name + redZone + 8 ≤ 2 ^ 64 :=
  fit_of_narrowFrameCheck h

/-- **The check of the kernel of an accepted record** at the frame of its code. -/
theorem kernelData_check (hf : R.Fits) (h : R.accepts name = true) :
    (R.kernelData hf name (R.frame name) (frame_fit h)).check = true :=
  NarrowProgKernelData.check_of_frameCheck
    (d := (R.kernelData hf name (R.frame name) (frame_fit h)).toNarrowProgKernelData)
    (σ := hashLayout R.nMem R.nReg R.nOut) rfl rfl h

/-- **The linked function of an accepted record**: its compiled program at the frame of the
    code, with the meaning `R.refVals` zero extended to 64 bits. -/
def kernel (hf : R.Fits) (h : R.accepts name = true) : LinkedFn :=
  (R.kernelData hf name (R.frame name) (frame_fit h)).kernel (kernelData_check hf h)

/-- **The linked function of an accepted record at the System V convention**: the code of
    `kernel` at the clobber set without the callee-saved registers. -/
def kernelAbi (hf : R.Fits) (h : R.accepts name = true) : LinkedFn :=
  (R.kernelData hf name (R.frame name) (frame_fit h)).abiKernel (kernelData_check hf h)

/-- Unfolding lemma: the meaning of the linked function at the System V convention is the
    reference function of the record, its words zero extended to 64 bits. -/
theorem kernelAbi_sem (hf : R.Fits) (h : R.accepts name = true) (vals : List Value) :
    (kernelAbi hf h).sem vals = (R.refVals vals).map fun r => arrVal (widenWords r) := rfl

/-- **The code of an accepted record meets the contract of its linked function.** -/
theorem kernel_meets (hf : R.Fits) (h : R.accepts name = true) : (kernel hf h).Meets :=
  NarrowTemplateKernelData.meets (kernelData_check hf h)

/-- The parameters read off the layout of the kernel are `hashIns`. -/
theorem kernelData_ins (hf : R.Fits) (F : Nat) :
    layoutIns (redLayout (hashLayout R.nMem R.nReg R.nOut) F) = hashIns R.nMem R.nReg R.nOut :=
  (layoutIns_redLayout _ _).trans (layoutIns_hashLayout R.nMem R.nOut hf.2.1)

/-- **The kernel of an accepted record is a linked kernel** of the out shape, with the
    destination at `%rdi`. -/
theorem kernel_linked (hf : R.Fits) (h : R.accepts name = true) : LinkedKernel (kernel hf h) :=
  NarrowTemplateKernelData.linked (po := "RDI") (kernelData_check hf h) (kernelData_ins hf _)
    (hashLayout_phys R.nMem R.nOut hf.2.1) List.mem_cons_self
    (hashIns_gpOk R.nMem R.nOut hf.2.1) (show phys "RDI" = "%rdi" by decide)

/-- **The code of an accepted record meets the contract at the System V convention.** -/
theorem kernelAbi_meets (hf : R.Fits) (h : R.accepts name = true) : (kernelAbi hf h).Meets :=
  NarrowTemplateKernelData.meets_abi (kernelData_check hf h)

/-- **The kernel of an accepted record at the System V convention is a linked kernel** of the
    out shape, with the destination at `%rdi`. -/
theorem kernelAbi_linked (hf : R.Fits) (h : R.accepts name = true) :
    LinkedKernel (kernelAbi hf h) :=
  NarrowTemplateKernelData.linked_abi (po := "RDI") (kernelData_check hf h) (kernelData_ins hf _)
    (hashLayout_phys R.nMem R.nOut hf.2.1) List.mem_cons_self
    (hashIns_gpOk R.nMem R.nOut hf.2.1) (show phys "RDI" = "%rdi" by decide)

/-- **An accepted record gives a linked kernel that meets the specification of the record**:
    at the System V convention the code meets the contract of its linked function, the linked
    function is a linked kernel, and its meaning is the reference function `R.refVals`, its
    words zero extended to 64 bits. -/
theorem kernelAbi_correct (hf : R.Fits) (h : R.accepts name = true) :
    (kernelAbi hf h).Meets ∧ LinkedKernel (kernelAbi hf h) ∧
      ∀ vals, (kernelAbi hf h).sem vals =
        (R.refVals vals).map fun r => arrVal (widenWords r) :=
  ⟨kernelAbi_meets hf h, kernelAbi_linked hf h, kernelAbi_sem hf h⟩

end RoundHash

/-! ## 5. The SHA-2 compression -/

/-- The chaining words of an input array of the SHA-2 compression. -/
def sha2Chain {w : Nat} (a : Fin 24 → BitVec w) : Fin 8 → BitVec w := fun i => a ⟨i.1, by omega⟩

/-- The message words of an input array of the SHA-2 compression. -/
def sha2Msg {w : Nat} (a : Fin 24 → BitVec w) : Fin 16 → BitVec w :=
  fun j => a ⟨8 + j.1, by omega⟩

/-- The record of the SHA-2 compression at a width held in 64-bit slots has a narrow kernel. -/
theorem sha2RoundHash_fits (P : Sha2FamilyParams) (hw : wideW P.w = 64) :
    (sha2RoundHash P).Fits :=
  ⟨hw, Nat.zero_le 4, (by decide : 8 * 8 ≤ 2 ^ 64)⟩

/-- The input array is that of its chaining words and its message words. -/
theorem sha2InWords_chain_msg {w : Nat} (a : Fin 24 → BitVec w) :
    sha2InWords (sha2Chain a) (sha2Msg a) = a := by
  funext i
  simp only [sha2InWords, sha2Chain, sha2Msg]
  grind

/-- **The reference function of the SHA-2 record on source values**: the output array decoded
    as 8 words and the input array as 24 words, and, where every word lies below `2 ^ P.w`,
    `sha2CompressRef` at the low bits of the chaining words and of the message words. -/
theorem sha2RoundHash_refVals (P : Sha2FamilyParams) (hv hmv : Value) :
    (sha2RoundHash P).refVals [hv, hmv] =
      (dec (.arr 8 (.word 64)) hv).bind fun hh =>
      (dec (.arr 24 (.word 64)) hmv).bind fun hm =>
        if (∀ i : Fin 8, BitVec.toNat (hh i) < 2 ^ P.w) ∧
            (∀ i : Fin 24, BitVec.toNat (hm i) < 2 ^ P.w) then
          some (P.sha2CompressRef (sha2Chain (lowWords P.w hm)) (sha2Msg (lowWords P.w hm)))
        else none := by
  have hd : decRegs 0 [hv, hmv] = some ![] := by
    unfold decRegs
    rw [dite_eq_left fun i => i.elim0]
    exact congrArg some (Subsingleton.elim _ _)
  have hr (a : Fin 24 → BitVec P.w) (t : Fin 0 → BitVec P.w) :
      (sha2RoundHash P).ref (Fin.append a t) = P.sha2CompressRef (sha2Chain a) (sha2Msg a) :=
    (congrArg₂ (fun x y => (sha2RoundHash P).ref (Fin.append x y))
      (sha2InWords_chain_msg a).symm (Subsingleton.elim t ![])).trans (sha2RoundHash_ref P _ _)
  unfold RoundHash.refVals
  refine (ite_eq_left rfl).trans ?_
  refine Option.bind_congr fun hh _ => Option.bind_congr fun hm _ => ?_
  refine (congrArg (fun x => Option.bind x _) hd).trans ?_
  exact ite_congr
    (propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun i => i.elim0⟩⟩)
    (fun _ => congrArg some (hr _ _)) fun _ => rfl

/-- **An accepted SHA-2 record gives a linked kernel of the SHA-2 compression** at the
    parameters `P`: the code meets its contract at the System V convention, the function is a
    linked kernel, and on an output array `hv` and an input array `hmv` whose words lie below
    `2 ^ P.w` its meaning is `sha2CompressRef`, the result words zero extended to 64 bits. -/
theorem sha2RoundHash_kernelAbi_correct (P : Sha2FamilyParams) (hw : wideW P.w = 64)
    {name : String} (h : (sha2RoundHash P).accepts name = true) :
    (RoundHash.kernelAbi (sha2RoundHash_fits P hw) h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi (sha2RoundHash_fits P hw) h) ∧
      ∀ hv hmv, (RoundHash.kernelAbi (sha2RoundHash_fits P hw) h).sem [hv, hmv] =
        ((dec (.arr 8 (.word 64)) hv).bind fun hh =>
          (dec (.arr 24 (.word 64)) hmv).bind fun hm =>
          if (∀ i : Fin 8, BitVec.toNat (hh i) < 2 ^ P.w) ∧
              (∀ i : Fin 24, BitVec.toNat (hm i) < 2 ^ P.w) then
            some (P.sha2CompressRef (sha2Chain (lowWords P.w hm)) (sha2Msg (lowWords P.w hm)))
          else none).map fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun hv hmv =>
    congrArg (Option.map _) (sha2RoundHash_refVals P hv hmv)⟩

end CatCrypt.Crypto.SecureCompilation.HashTemplate
