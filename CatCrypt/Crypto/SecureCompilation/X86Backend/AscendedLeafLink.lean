/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
public import CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeLeafKeep
public import CatCrypt.Crypto.SecureCompilation.X86Backend.RunASim
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LeafFrame
public import CatCrypt.Crypto.Hax.Module

/-!
# Decoded straight-line leaf kernels as linked functions

A leaf kernel is a decoded block `blk.map .op ++ [.ret]`: straight-line instructions followed by
`ret`. The keep check `keepCheckAnyAtB` and the constant-time check `bytesCTCheck` of the block,
with the value of the straight-line run `runBlockA`, give the callee specification `CalleeSpec`
of the block.

## Main results

* `calleeSpec_of_keepCheckAny`: `CalleeSpec` of a decoded block from `keepCheckAnyAtB`.
* `runL_block`, `runOf_block`: the runs of a decoded straight-line block are that of
  `runBlockA`, with the leakage `blockLeakA`.
* `ct_of_check`: constant time of the block from `bytesCTCheck`.
* `calleeSpec_of_block`: `CalleeSpec` of a straight-line leaf from the two checks and the
  postcondition at the state of `runBlockA`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafLink

open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.LeafFrame
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.MachineConstantTime
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrLeak (runL_det)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.CT

/-! ## The specification of a checked block -/

/-- **The specification of a compiled kernel under the framed or the leaf keep check.** Let the
    decoded block `q` be accepted by `keepCheckAnyAtB` with the clobber set of `c`, a room of
    `G` bytes and the policy `P`, whose out windows are disjoint from the room at every entry
    state that satisfies the precondition, with the footprint inside that of `c`. Let `q` run
    from every such state to a state that satisfies the postcondition, with a trace that depends
    on the public data only. Then the leaky run of `q` meets `c`. -/
theorem calleeSpec_of_keepCheckAny {r : DoitRegime} {q : List RInstr} {c : CalleeSig}
    {G : Nat} {P : StorePol} (hk : keepCheckAnyAtB q c.clob G P = true)
    (hsep : ∀ s, c.pre s → WinSep P G s.regs)
    (hfoot : ∀ s x, KeepFoot ⟨0, P.wins⟩ G s.regs x → c.foot s x)
    (hrun : ∀ s, c.pre s → ∃ t s', RunL r (fun _ _ => True) q 0 s t s' ∧ c.post s s')
    (hct : ConstantTimeRel (fun s₁ s₂ => c.pub s₁ s₂ ∧ c.pre s₁ ∧ c.pre s₂)
      (fun s t => ∃ s', RunL r (fun _ _ => True) q 0 s t s')) :
    CalleeSpec (runOf r q) c where
  halts s hs := (hrun s hs).imp fun _ ⟨s', h, _⟩ => ⟨s', h⟩
  rsp s _ _ hs hX := ((keepCheckAnyAtB_sound hk).2 hX (hsep s hs)).1
  keep s _ _ hs hX := ((keepCheckAnyAtB_sound hk).2 hX (hsep s hs)).2.1
  frame s _ _ hs hX x hx :=
    ((keepCheckAnyAtB_sound hk).2 hX (hsep s hs)).2.2 x fun hf => hx (hfoot _ x hf)
  post s t s' hs hX := by
    obtain ⟨t₀, s₀, ht₀, hp⟩ := hrun s hs
    obtain ⟨_, rfl⟩ := runL_det ht₀ hX
    exact hp
  ct s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp hX₁ hX₂ :=
    hct s₁ s₂ t₁ t₂ ⟨hp, h₁, h₂⟩ ⟨s₁', hX₁⟩ ⟨s₂', hX₂⟩

/-! ## The run of a straight-line block -/

/-- **The run of a decoded straight-line block**: from index `0` it reaches the final `ret` in
    the state of `runBlockA`, with the leakage `blockLeakA`. -/
theorem runL_block {r : DoitRegime} {ok : AState → JInstr 64 → Prop} (blk : List (JInstr 64))
    (sa : AState) (h : BlockOk ok sa blk) :
    RunL r ok (blk.map RInstr.op ++ [RInstr.ret]) 0 sa (blockLeakA r sa blk)
      (runBlockA sa blk) := by
  have h' := RunASim.runL_seg (r := r) (ok := ok)
    (prog := blk.map RInstr.op ++ [RInstr.ret]) [RInstr.ret] blk [] sa (ℓ := [])
    (sa' := runBlockA sa blk) (by simp) h (.ret (by simp))
  simpa using h'

/-- **The runs of a decoded straight-line block** are the run of `runBlockA`, with the leakage
    `blockLeakA`. -/
theorem runOf_block {r : DoitRegime} (blk : List (JInstr 64)) (s : AState) (t : List CTLeak)
    (s' : AState) :
    runOf r (blk.map RInstr.op ++ [RInstr.ret]) s t s' ↔
      t = blockLeakA r s blk ∧ s' = runBlockA s blk := by
  have h0 := runL_block (r := r) blk s (blockOk_true blk s)
  constructor
  · exact fun h => runL_det h h0
  · rintro ⟨rfl, rfl⟩
    exact h0

/-- **Constant time of a decoded straight-line block from the decision**: the leakage of two
    runs from states agreeing on `A` is equal when `bytesCTCheck` accepts the block at no
    frame word. -/
theorem ct_of_check {r : DoitRegime} {A : PubA} {blk : List (JInstr 64)}
    (h : bytesCTCheck r [] A (blk.map RInstr.op ++ [RInstr.ret]) = true)
    {s₁ s₂ : AState} {t₁ t₂ : List CTLeak} {s₁' s₂' : AState} (hp : A.Agree s₁ s₂)
    (h₁ : runOf r (blk.map RInstr.op ++ [RInstr.ret]) s₁ t₁ s₁')
    (h₂ : runOf r (blk.map RInstr.op ++ [RInstr.ret]) s₂ t₂ s₂') : t₁ = t₂ := by
  have hsep : ∀ (sa : AState) (i : JInstr 64), FrameSep [] sa i := by
    simp [FrameSep]
  have hok : ∀ sa, BlockOk (FrameSep []) sa blk := fun sa =>
    BlockOk.mono (fun _ _ _ => hsep _ _) blk sa (blockOk_true blk sa)
  obtain ⟨rfl, -⟩ := (runOf_block blk s₁ t₁ s₁').1 h₁
  obtain ⟨rfl, -⟩ := (runOf_block blk s₂ t₂ s₂').1 h₂
  exact bytesCTCheck_sound h s₁ s₂ _ _ hp ⟨_, runL_block blk s₁ (hok s₁)⟩
    ⟨_, runL_block blk s₂ (hok s₂)⟩

/-- **The specification of a checked straight-line leaf.** The block `blk` followed by `ret`
    meets `c` when the keep check and the constant-time check accept it, the public data of `c`
    determines that of the constant-time check, and the state of `runBlockA` satisfies the
    postcondition of `c`. -/
theorem calleeSpec_of_block {r : DoitRegime} {blk : List (JInstr 64)} {c : CalleeSig} {G : Nat}
    {P : StorePol} {A : PubA}
    (hk : keepCheckAnyAtB (blk.map RInstr.op ++ [RInstr.ret]) c.clob G P = true)
    (hct : bytesCTCheck r [] A (blk.map RInstr.op ++ [RInstr.ret]) = true)
    (hpub : ∀ s₁ s₂, c.pub s₁ s₂ → A.Agree s₁ s₂)
    (hsep : ∀ s, c.pre s → WinSep P G s.regs)
    (hfoot : ∀ s x, KeepFoot ⟨0, P.wins⟩ G s.regs x → c.foot s x)
    (hpost : ∀ s, c.pre s → c.post s (runBlockA s blk)) :
    CalleeSpec (runOf r (blk.map RInstr.op ++ [RInstr.ret])) c := by
  refine calleeSpec_of_keepCheckAny hk hsep hfoot ?_ ?_
  · exact fun s hs => ⟨_, _, runL_block blk s (blockOk_true blk s), hpost s hs⟩
  · exact fun _ _ _ _ hp h₁ h₂ =>
      ct_of_check hct (hpub _ _ hp.1) h₁.choose_spec h₂.choose_spec

end CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafLink
