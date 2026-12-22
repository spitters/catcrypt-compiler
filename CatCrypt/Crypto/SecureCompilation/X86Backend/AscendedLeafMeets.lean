/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
public import CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafSpec
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract
public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkedKernel

/-!
# A leaf kernel on arrays of words as a linked kernel

The record `leafRecord` of a leaf kernel on arrays of `n` words meets the contract
`LinkedFn.contract` when its code meets the signature `recordSig`, and is then a linked kernel
`LinkedKernel` of the out shape.

## Main results

* `leafSep_of_entryAt`: the resources of a call give `LeafSep`.
* `leafRecord_callSite`: the precondition of the record at its call sites.
* `leafRecord_meets`: the contract from the callee specification of the decoded code.
* `leafRecord_linked`: the record as a linked kernel.
* `valKind_of_arrNat`: the parameter kind of a value with a number of `n` words.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafMeets

open CatCrypt.Crypto.SecureCompilation.SepLogic
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (phys gpOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafRecord
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafSpec
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Haxc (AbiLayout AbiArg ArgKind wordsAt CalleeData
  linkedKinds valKind)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel KernelShape)
open CatCrypt.Crypto.Hax (LinkedFn insArrArgs)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)

/-- The register of a pointer region is among the registers the layout reads. -/
theorem mem_abiRegs_of_regions {σ : AbiLayout} {p : String × Nat} (hp : p ∈ σ.regions) :
    p.1 ∈ abiRegs σ := by
  obtain ⟨a, ha, hr⟩ := List.mem_filterMap.1 hp
  have hreg : a.reg = p.1 := by grind [AbiArg.region]
  have hm : a.reg ∈ σ.args.map (·.reg) := List.mem_map_of_mem ha
  grind [abiRegs]

/-- **The words of the pointer regions lie outside the frame** of a linked function at the
    resources of each of its calls. -/
theorem leafSep_of_entryAt {l : LinkedFn} {a : CallVar} {s : AState}
    (h : (l.entryAt a).holds s) : LeafSep l.layout l.frame s := by
  obtain ⟨⟨-, hregs, hd, -, -⟩, -⟩ := h
  have hreg : ∀ r ∈ abiRegs l.layout, s.regs r = a.rv r := hregs
  intro p hp j hj x hx hfr
  have h1 : Loc.mem x ∈ wordsLocs (regionWords (a.rv p.1) p.2) := by
    rw [← hreg p.1 (mem_abiRegs_of_regions hp)]
    exact Set.mem_biUnion (x := s.regs p.1 + BitVec.ofNat 64 (8 * j)) ⟨j, hj, rfl⟩ ⟨x, hx, rfl⟩
  have h2 : InFrame (a.rv "%rsp") l.frame x := hreg "%rsp" List.mem_cons_self ▸ hfr
  have h3 : Loc.mem x ∈ stackRoom a.sp l.frame := ⟨x, h2, rfl⟩
  exact Set.disjoint_left.1 hd (Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, h1⟩))
    (Or.inr (Or.inr (Or.inr h3)))

variable {name : String} {ps : List (String × String)} {po : String} {n G red : Nat}
  {clob : List String} {sem : List Value → Option Value}
  {sem_res : ∀ vals v, sem vals = some v → (dec (.arr n (.word 64)) v).isSome = true}
  {bytes : List (BitVec 8)}

/-- **The precondition of the record at its call sites.** -/
theorem leafRecord_callSite :
    (leafRecord name ps po n G red clob sem sem_res bytes).CallSitePre
      fun vals => (sem vals).isSome = true := by
  intro a s h hd
  have hv : (leafLayout ps po n G).args.map (·.read s) = a.vals := (holds_entryAt h).2.2.1
  have hs : (sem ((leafLayout ps po n G).args.map (·.read s))).isSome = true := by grind
  exact ⟨leafSep_of_entryAt h, hs⟩

/-- **The record of a leaf kernel meets its contract** when its code decodes to `q`, the leaky
    run of `q` meets the signature of the record, and the result register is the register of a
    parameter. -/
theorem leafRecord_meets {q : List RInstr} (hdec : decodeLprog bytes = some q)
    (hX : CalleeSpec (runOf .doitm q)
      (recordSig (leafRecord name ps po n G red clob sem sem_res bytes)))
    (hpo : po ∈ ps.map (·.2)) :
    (leafRecord name ps po n G red clob sem sem_res bytes).Meets := by
  have hR : (po, n) ∈ (leafLayout ps po n G).regions := mem_leafLayout_regions hpo
  have hA : po ∈ abiRegs (leafLayout ps po n G) := mem_abiRegs_of_regions hR
  refine meets_of_calleeSpec hdec hX
    (fun a s hs => leafRecord_callSite a s (entryAt_of_pre hs) (sem_isSome_of_pre hs)) ?_ ?_ ?_
    (fun s₁ s₂ hp => LinkedFn.pub_of_regs _ s₁ s₂ hp.1 hp.2)
  · intro r hr
    simpa [recordSig] using hr
  · intro a s x hs hx
    have hregs := (holds_entryAt (entryAt_of_pre hs)).1
    rcases hx with hF | ⟨w, hw, hin⟩
    · exact Or.inl hF
    · obtain rfl := List.mem_singleton.1 hw
      obtain ⟨j, hj, hin⟩ := exists_inRange8_of_inWin hin
      have hloc : Loc.mem x ∈ resLocs (entryRegs a.rv) (leafLayout ps po n G).result := by
        refine Set.mem_biUnion (x := a.rv po + BitVec.ofNat 64 (8 * j)) ⟨j, hj, rfl⟩ ⟨x, ?_, rfl⟩
        rw [← hregs _ hA]
        exact hin
      exact Or.inr ⟨hloc, not_ret_of_resRegion (entryAt_of_pre hs) rfl hR hloc⟩
  · intro a s s' hs hp
    have hregs := (holds_entryAt (entryAt_of_pre hs)).1
    have hvals := (holds_entryAt (entryAt_of_pre hs)).2.2.1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (sem_isSome_of_pre hs)
    refine ⟨v, hv, ?_⟩
    have hvals' : (leafLayout ps po n G).args.map (·.read s) = a.vals := hvals
    rw [hp v (by rw [hvals']; exact hv)]
    change Value.array (wordsAt s'.mem (s.regs po) n) = Value.array (wordsAt s'.mem (a.rv po) n)
    rw [hregs _ hA]

/-- The parameter kinds of the record: `n` words, one per parameter. -/
theorem linkedKinds_leafRecord :
    linkedKinds (leafRecord name ps po n G red clob sem sem_res bytes) =
      ps.map fun _ => ArgKind.words n := by
  simp only [linkedKinds, leafRecord, List.map_map]
  rfl

/-- A value with a number of `n` words is an array of `n` words. -/
theorem valKind_of_arrNat {v : Value} {a : Nat} (h : arrNat n v = some a) :
    valKind v = ArgKind.words n := by
  cases v <;> simp_all [arrNat, valKind]

/-- **The record of a leaf kernel is a linked kernel** of the out shape with the destination
    `pn`, when its code meets its contract, its parameter registers are distinct, its frame and
    the return word fit below `2 ^ 64`, its meaning returns values only on arrays of `n` words,
    and the region back half reads the parameters `ins` off its layout. -/
theorem leafRecord_linked
    (hmeets : (leafRecord name ps po n G red clob sem sem_res bytes).Meets)
    (hnd : (ps.map (·.2)).Nodup) (hG : G + 8 ≤ 2 ^ 64)
    (hkinds : ∀ vals v, sem vals = some v → vals.map valKind = ps.map fun _ => ArgKind.words n)
    {ins : List (String × ArgKind)} {pn : String}
    (hins : (ps.map fun p => ((p.2.drop 1).toString).toUpper).mapIdx
      (fun i a => (a, match insArrArgs (ps.map fun _ => ArgKind.words n) i with
        | some m => ArgKind.words m
        | none => .scalar)) = ins)
    (hargs : ps.map (fun p => (p.2, ArgKind.words n)) = ins.map fun q => (phys q.1, q.2))
    (hdest : (pn, ArgKind.words n) ∈ ins) (hgp : ∀ q ∈ ins, gpOk q.1 = true)
    (hpn : phys pn = po) :
    LinkedKernel (leafRecord name ps po n G red clob sem sem_res bytes) where
  res_slice t ht := by cases ht
  sem_kinds vals v hv := (hkinds vals v hv).trans linkedKinds_leafRecord.symm
  kinds _ _ := by
    rw [linkedKinds_leafRecord]
    simp [leafRecord, leafLayout, Function.comp_def]
  arity := by simp [leafRecord, leafLayout]
  args_nodup := by simpa [leafRecord, leafLayout, Function.comp_def] using hnd
  frame_fit := hG
  callSite := leafRecord_callSite
  code c hc := by
    refine ⟨.out pn n ?_ rfl, hmeets⟩
    have hci : c.ins = ins := by
      obtain ⟨-, -, hcargs, -, -, -, -, -, -, -, -, harr⟩ := LinkedFn.calleeData_eq hc
      unfold CalleeData.ins
      rw [hcargs, harr, ← hins]
      simp only [leafRecord, leafLayout, List.map_map]
      rfl
    subst hpn
    rw [hci]
    refine ⟨?_, hdest, rfl, hgp, fun s x hx => ?_⟩
    · simpa [leafRecord, leafLayout, Function.comp_def] using hargs
    · rcases hx with hF | ⟨w, hw, hin⟩
      · exact Or.inl hF
      · obtain rfl := List.mem_singleton.1 hw
        exact Or.inr (exists_inRange8_of_inWin hin)

end CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafMeets
