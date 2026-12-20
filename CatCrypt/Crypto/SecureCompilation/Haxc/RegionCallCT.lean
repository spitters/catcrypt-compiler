/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.ComposeV1
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkRoute

@[expose] public section

set_option autoImplicit false

/-!
# Byte-level constant time of a calling body

The region back half `regionBack` compiles a program with calls of linked functions to
the bytes of the function followed by the code of the table `T` of the called functions that
`regionCallee` finds, and gates the function with the constant-time decision with calls of
linked callees `AbiLayout.ctCheckRXT` at the interface of the table (`calleeCtB`): the clobber
set `CalleeTab.clobB`, the public argument registers `CalleeTab.ctIfc` and the destinations
`CalleeTab.ctDst` at the call targets, and the frame of the table. This module reads the gate
back: the bytes decode to the program `pr` of the function followed by the region of the
blocks of the functions of `T` with its targets raised by `pr.length`, and two runs of these
bytes from entry states related by the public data of the layout have equal leakage traces
when the leaky runs of each block meet an interface within that of its function.

## Main results

* `regionCoB_remoteSym`: the remote symbols of a calling body that passes the gate are
  symbols of its table.
* `regionBack_spec_callee`: a result of `regionBack` on a program with `call` has the
  table `T` that `regionCallee` finds at the export of the legalised program, a nonempty
  sublist of the linked functions with distinct symbols; the program `pr` of the function
  passes `ctCheckRXT` at the interface of `T`; and at the blocks the codes of `T` decode to,
  the code of `T` is their region and the bytes decode to `pr` followed by that region.
* `LinkedFn.calleeData_callPub`: the data of a linked function relates by its public
  relation two entry states that agree on `%rsp` and its public argument registers.
-/

namespace CatCrypt.Crypto.SecureCompilation.Haxc

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCTCall
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.CT
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions (exportR)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem (LinstrRM)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (remoteSym_mem_names
  regionBack_spec_tab calleeBytes_tab regionCallee_fns_ne_nil)

/-- The remote symbols of a body that passes `regionCoB` at a table are symbols of the table:
    the decode of the call sites of the gate (`calleeBodyBT_spec`) at the class
    `ImageAddrCallW.printedAddrCWB` (`remoteSym_mem_names`). -/
theorem regionCoB_remoteSym {σ : AbiLayout} {nm : String → String} {body : Lcmd}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {cert : List (String × String)}
    {T : CalleeTab} {fn : String} (h : regionCoB σ nm body t code res cert (some T) fn = true) :
    ∀ i ∈ body, ∀ f, X86Backend.LprogBytes.remoteSym i.li_i = some f → f ∈ T.names := by
  have hpr := (regionCoB_callee h).1
  simp only [regionCoB, renImageB, Option.all_some, Bool.and_eq_true] at h
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩⟩ := h
  exact remoteSym_mem_names hpr (calleeBodyBT_spec.mp hb).decode

/-- **The bytes and the gate of a calling body, at its table.** A result `(P, bytes)` of
    `regionBack σ a p linked` on a program `p` with `call` has the table `T` that
    `regionCallee` finds at the export `r0` of the legalised program: a nonempty sublist of
    `linked` with distinct symbols and nonempty codes. The program `pr` of the function
    passes the constant-time decision with calls of linked callees `σ.ctCheckRXT` at the
    clobber set `T.clobB`, the public argument registers `T.ctIfc`, the frame `T.frame` and the
    destinations `T.ctDst` of the table. For every map `q` such that the code of each
    function `c` of `T` decodes to `q c`, the block `q c` has no `call`, the code of the table
    is the region of these blocks at the entry offsets and indices of the table
    (`CalleeTab.regionBlocks`), and the bytes decode to `pr` followed by the region program
    with its targets raised by `pr.length` (`calleeBytes_decode`). -/
theorem regionBack_spec_callee {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBack σ a p linked = some (P, bytes))
    (hcf : p.callFree = false) :
    ∃ T : CalleeTab, (∃ r0, exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
        ∧ regionCallee linked (legalizeRegion p) r0.code = some (some T))
      ∧ T.fns.Sublist linked ∧ T.fns ≠ [] ∧ T.names.Nodup ∧ (∀ c ∈ T.fns, c.bytes ≠ [])
      ∧ ∃ pr : List RInstr,
        σ.ctCheckRXT T.clobB (T.ctIfc pr.length) T.frame (T.ctDst pr.length) pr = true
        ∧ ∀ q : CalleeData → List RInstr, (∀ c ∈ T.fns, decodeLprog c.bytes = some (q c)) →
          (∀ c ∈ T.fns, ∀ tg, RInstr.call tg ∉ q c)
          ∧ X86Backend.LprogBytesLinkReloc.RegionBlocks T.bytes T.names
              (fun g => T.entryOff (T.symPos g)) (fun g => T.entryIdx (T.symPos g))
              (X86Backend.LprogBytesLinkReloc.regionCode (T.regionEntries q))
              (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))
          ∧ decodeLprog bytes = some (pr ++ shiftProg pr.length
              (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) := by
  obtain ⟨T, r0, hr0, hcT, -, w, r, b, cert, -, -, -, hbs, hg, hct, -⟩ :=
    regionBack_spec_tab h hcf
  have hnd : T.names.Nodup := by
    have hg' := hg
    simp only [regionCoB, Option.all, Bool.and_eq_true] at hg'
    obtain ⟨⟨⟨⟨⟨⟨hnd0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hg'
    exact of_decide_eq_true hnd0
  obtain ⟨pr, hp, hctp⟩ := calleeCtB_tab hct
  obtain ⟨hpr, hnoc⟩ := regionCoB_callee hg
  have hne := regionCallee_fns_ne_nil hcT
  have hneB := (calleeBytes_tab hbs).2.1
  refine ⟨T, ⟨r0, hr0, hcT⟩, regionCallee_sublist hcT, hne, hnd, hneB, pr, hctp,
    fun q hdecq => ?_⟩
  have hnoq : ∀ c ∈ T.fns, ∀ tg, RInstr.call tg ∉ q c := fun c hc => hnoc c hc _ (hdecq c hc)
  have hR := T.regionBlocks hne q hdecq hneB hnoq T.names (fun _ h => h)
  obtain ⟨pr', hp', hd⟩ := calleeBytes_decode hbs hpr (regionCoB_remoteSym hg) hR.decode
  rw [hp, Option.some.injEq] at hp'
  subst hp'
  exact ⟨hnoq, hR, hd⟩

/-- **The public relation of the data of a linked function**: two entry states that agree
    on `%rsp` and on the public argument registers `pubRegs` of the data of a linked
    function `l` are related by its public relation (`LinkedFn.pub_of_regs`). -/
theorem _root_.CatCrypt.Crypto.Hax.LinkedFn.calleeData_callPub
    {l : CatCrypt.Crypto.Hax.LinkedFn} {c : CalleeData} (h : l.calleeData = some c)
    (s₁ s₂ : AState) (hag : (callPub c.pubRegs).Agree s₁ s₂) : c.pub s₁ s₂ := by
  obtain ⟨res, -, rfl⟩ := Option.map_eq_some_iff.mp h
  refine l.pub_of_regs s₁ s₂ (hag.1 _ List.mem_cons_self) fun x hx hp => hag.1 _ ?_
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hp⟩, rfl⟩)

end CatCrypt.Crypto.SecureCompilation.Haxc
