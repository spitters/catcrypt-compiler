/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets

/-!
# Entry states of a linked function

`LinkedFn.entryAt` is the assertion that the resources of a call of a linked function hold at
an entry state. This module gives its introduction rule at the logical variables read off the
state itself: the register file of the state, the values its layout reads there, and a return
index. The rule asks for facts about addresses only: the cells of each pointer region are
pairwise separated, no region byte lies in the return word or in the frame below the stack
register, the read-only regions are separated from the region of an out result, no parameter
is a stack parameter, the parameter registers are distinct, and the return word holds the
return index.

## Main definitions

* `callVarAt`: the logical variables of a call read off an entry state.

## Main results

* `entryAt_callVarAt`: the resources of a call hold at an entry state that meets the address
  conditions above, at the logical variables `callVarAt`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnEntry

open CatCrypt.Crypto.SecureCompilation.SepLogic
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (InFrame)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets
  (regionsOwn_fp_subset mem_regionLocs mem_fp_foldr_conj holds_foldr_conj regions_pairwise
    eq_of_isResRegion not_inFrame_of_inRange8_self)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState InRange8 Disjoint8 read64)
open CatCrypt.Crypto.Hax (LinkedFn)
open CatCrypt.Crypto.SecureCompilation.Haxc (stackArgReg)
open Footprinted SAssert

/-- **The logical variables of a call read off an entry state** `s`: the register file of `s`,
    the values the layout of `l` reads at `s`, and the return index `ret`. -/
def callVarAt (l : LinkedFn) (s : AState) (ret : Nat) : CallVar :=
  ⟨s.regs, l.layout.args.map (·.read s), ret⟩

/-- **The resources of a call at an entry state.** Let the parameter registers of the layout of
    `l` be distinct and none a stack parameter, and the frame of `l` fit with the return word
    below `2 ^ 64`. Let the cells of each pointer region at `s` be pairwise separated, no byte
    of a region cell lie in the return word at the stack register or in the frame below it,
    every cell of a read-only region be separated from every cell of the region of an out
    result, and the return word hold `ret`. Then the resources of a call of `l` hold at `s` at
    the logical variables `callVarAt l s ret`. -/
theorem entryAt_callVarAt {l : LinkedFn} {s : AState} {ret : Nat}
    (hnd : (l.layout.args.map (·.reg)).Nodup)
    (hstk : ∀ a ∈ l.layout.args, ∀ k, a.reg ≠ stackArgReg k)
    (hfb : l.frame + 8 ≤ 2 ^ 64)
    (harr : ∀ r m, (r, m) ∈ l.layout.regions → ∀ i j, i < j → j < m →
      Disjoint8 (s.regs r + BitVec.ofNat 64 (8 * i)) (s.regs r + BitVec.ofNat 64 (8 * j)))
    (hout : ∀ r m, (r, m) ∈ l.layout.regions → ∀ k, k < m → ∀ y,
      InRange8 (s.regs r + BitVec.ofNat 64 (8 * k)) y →
        ¬ InRange8 (s.regs "%rsp") y ∧ ¬ InFrame (s.regs "%rsp") l.frame y)
    (hro : ∀ p ∈ l.layout.regions, ∀ p' ∈ l.layout.regions, isResRegion l.layout p = false →
      isResRegion l.layout p' = true → ∀ k, k < p.2 → ∀ k', k' < p'.2 →
        Disjoint8 (s.regs p.1 + BitVec.ofNat 64 (8 * k)) (s.regs p'.1 + BitVec.ofNat 64 (8 * k')))
    (hret : read64 s.mem (s.regs "%rsp") = BitVec.ofNat 64 ret) :
    (l.entryAt (callVarAt l s ret)).holds s := by
  have hown : ∀ r m, (r, m) ∈ l.layout.regions → (arrOwn (s.regs r) m).holds s := by
    grind [holds_arrOwn]
  refine ⟨⟨?d1, fun _ _ => rfl, ?d2, ⟨⟨?dro, holds_foldr_conj fun (p : String × Nat) hp =>
    hown p.1 p.2 (List.mem_filter.1 hp).1, ?res⟩, rfl⟩, ?d3, ?hret, ?d4, trivial, ?d5, trivial,
    trivial⟩, fun a ha k hk => absurd hk (hstk a ha k), trivial⟩
  case d1 =>
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ h
    rcases h with (h | h) | h | h | h | h
    · obtain ⟨_, _, _, _, _, _, _, he⟩ := mem_regionLocs (regionsOwn_fp_subset _ _ h)
      cases he
    · obtain ⟨_, _, _, _, _, _, _, he⟩ := mem_regionLocs h
      cases he
    · obtain ⟨_, _, he⟩ := h
      cases he
    · obtain ⟨_, ⟨_, hn⟩, he⟩ := h
      cases he
      exact hn hr
    · obtain ⟨_, he⟩ := h
      cases he
    · obtain ⟨_, _, he⟩ := h
      cases he
  case d2 =>
    rw [Set.disjoint_left]
    intro x hx hR
    have hx' : x ∈ regionLocs l.layout s.regs := by
      rcases hx with hx | hx
      · exact regionsOwn_fp_subset _ _ hx
      · exact hx
    obtain ⟨r, m, k, y, hr, hk, hy, rfl⟩ := mem_regionLocs hx'
    obtain ⟨n1, n2⟩ := hout r m hr k hk y hy
    rcases hR with ⟨z, hz, he⟩ | ⟨_, -, he⟩ | ⟨_, he⟩ | ⟨z, hz, he⟩
    · cases he
      exact n1 hz
    · cases he
    · cases he
    · cases he
      exact n2 hz
  case d3 =>
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hR
    rcases hR with ⟨_, -, he⟩ | ⟨_, he⟩ | ⟨z, hz, he⟩
    · cases he
    · cases he
    · cases he
      exact not_inFrame_of_inRange8_self hfb hy hz
  case d4 =>
    rw [Set.disjoint_left]
    rintro _ ⟨r, -, rfl⟩ (⟨_, he⟩ | ⟨_, -, he⟩) <;> cases he
  case d5 =>
    rw [Set.disjoint_left]
    rintro _ ⟨f, rfl⟩ ⟨_, -, he⟩
    cases he
  case hret =>
    change readLE 8 s.mem (s.regs "%rsp") = BitVec.ofNat 64 ret
    rw [readLE_eight_eq_addrMem_read64]
    exact hret
  case res =>
    refine holds_bigSep.2 ⟨List.pairwise_map.2 ((((regions_pairwise hnd).filter _)).imp_of_mem
      fun hp hp' hne => ?_), fun P hP => ?_⟩
    · exfalso
      apply hne
      obtain ⟨r, n, hr, rfl⟩ := eq_of_isResRegion (List.mem_filter.1 hp).2
      obtain ⟨r', n', hr', rfl⟩ := eq_of_isResRegion (List.mem_filter.1 hp').2
      rw [hr] at hr'
      cases hr'
      rfl
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hP
      exact hown p.1 p.2 (List.mem_filter.1 hp).1
  case dro =>
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨⟨r0, m0⟩, hp, hxp⟩ := mem_fp_foldr_conj hx
    obtain ⟨P, hP, hxP⟩ := mem_fp_bigSep.1 hx'
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hP
    obtain ⟨hpr, hpn⟩ := List.mem_filter.1 hp
    obtain ⟨hpr', hpn'⟩ := List.mem_filter.1 hp'
    obtain ⟨w, ⟨k, hk, rfl⟩, y, hy, rfl⟩ := Set.mem_iUnion₂.1 hxp
    obtain ⟨w', ⟨k', hk', rfl⟩, y', hy', he⟩ := Set.mem_iUnion₂.1 hxP
    cases he
    exact Set.disjoint_left.1 (disjoint_wordLocs_iff.2
      (hro _ hpr _ hpr' (by simpa using hpn) hpn' k hk k' hk')) ⟨y, hy, rfl⟩ ⟨y, hy', rfl⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnEntry
