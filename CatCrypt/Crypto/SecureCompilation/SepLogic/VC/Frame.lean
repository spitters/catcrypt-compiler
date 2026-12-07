/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.SepLogic.VC.Core
public import CatCrypt.Crypto.SecureCompilation.SepLogic.VC.AddrM
public import Std.Tactic.Do

/-!
# The frame condition of `vcgen` over `RunM` from write sets

A `frames` clause of `vcgen` over `RunM σ T` with the default meet frame emits the side goal
`Std.WP.WP.Frames meet x (fun st => F.holds st.1) G` for a footprinted assertion `F` and a guard
`G`. It holds when the runs of `x` from the states of `G` write in a set that is disjoint from the
footprint of `F` (`frames_meet_of_writesUnder`).

`RunWritesUnder x P W` bounds the writes of the runs of `x` from the states satisfying `P`; it is
`RunWritesIn` restricted to a precondition, the form in which `SContract.keep` bounds writes.

## Main definitions

* `VC.RunWritesUnder`: every run of `x` from a state satisfying `P` keeps the locations outside
  `W` of the entry state.
* `VC.movWrites`: the write set of the 64-bit move.
* The tactic `frames_writes hW F [lemmas]` closes a `WP.Frames meet` side goal.

## Main results

* `VC.frames_meet_of_writesUnder`, `VC.frames_meet_of_writes`, `VC.frames_meet_of_writesAt`:
  the frame condition of the meet frame from a write set disjoint from the footprint.
* `VC.runWritesIn_pure`, `VC.runWritesUnder_bind`, `VC.runWritesIn_bind`,
  `VC.runWritesIn_bind_const`: write sets of runs.
* `VC.runWritesIn_execAM`, `VC.runWritesUnder_execAM`: write sets of a step of the address
  machine, from its step function.
* `VC.runWritesIn_execAM_label`, `VC.runWritesIn_execAM_cond`,
  `VC.runWritesUnder_execAM_mov64`, `VC.runWritesUnder_execAM_store64`,
  `VC.runWritesUnder_execAM_load64`: the write sets of the instruction shapes.
-/

@[expose] public section

set_option autoImplicit false
set_option experimental.vcgen true

namespace CatCrypt.Crypto.SecureCompilation.SepLogic.VC

open Std.WP Lean.Order
open CatCrypt.Crypto.Util (wp_apply_run triple_iff_run)
open Footprinted

universe u v

/-! ## Write sets of runs -/

section Writes

variable {σ T α β : Type u} {L : Type v} [Footprinted σ L]

/-- Every run of `x` from a state satisfying `P` keeps the locations outside `W` of the entry
    state. -/
def RunWritesUnder (x : RunM σ T α) (P : σ × T → Prop) (W : σ → Set L) : Prop :=
  ∀ s t a s' t', P (s, t) → x.run (s, t) = some (a, (s', t')) → AgreeOn (W s)ᶜ s s'

/-- A write set of all runs is a write set of the runs from `P`. -/
theorem RunWritesIn.under {x : RunM σ T α} {W : σ → Set L} (h : RunWritesIn x W)
    (P : σ × T → Prop) : RunWritesUnder x P W :=
  fun s t a s' t' _ hr => h s t a s' t' hr

/-- A write set can be enlarged. -/
theorem runWritesIn_mono {x : RunM σ T α} {W W' : σ → Set L} (h : RunWritesIn x W)
    (hW : ∀ s, W s ⊆ W' s) : RunWritesIn x W' :=
  fun s t a s' t' hr => agreeOn_anti (Set.compl_subset_compl.2 (hW s)) (h s t a s' t' hr)

/-- A return writes nothing. -/
theorem runWritesIn_pure (a : α) :
    RunWritesIn (pure a : RunM σ T α) (fun _ => (∅ : Set L)) := by
  intro s t b s' t' h
  cases h
  exact agreeOn_refl _ _

/-- **Sequencing under preconditions.** If `x` writes in `W` from `P`, every continuation
    writes in `V` from `Q a`, and every run of `x` from `P` ends in a state of `Q a` whose `V`
    lies in `W` of the entry state, then the sequence writes in `W` from `P`. -/
theorem runWritesUnder_bind {x : RunM σ T α} {f : α → RunM σ T β} {P : σ × T → Prop}
    {Q : α → σ × T → Prop} {W V : σ → Set L}
    (hx : RunWritesUnder x P W) (hf : ∀ a, RunWritesUnder (f a) (Q a) V)
    (h : ∀ s t a s' t', P (s, t) → x.run (s, t) = some (a, (s', t')) →
      Q a (s', t') ∧ V s' ⊆ W s) :
    RunWritesUnder (x >>= f) P W := by
  intro s t b s'' t'' hP hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨a, s', t'⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨hQ, hV⟩ := h s t a s' t' hP h₁
  exact agreeOn_trans (hx s t a s' t' hP h₁)
    (agreeOn_anti (Set.compl_subset_compl.2 hV) (hf a s' t' b s'' t'' hQ h₂))

/-- **Sequencing.** If `x` writes in `W`, every continuation writes in `V`, and `V` of every
    state that `x` reaches from `s` lies in `W s`, then the sequence writes in `W`. -/
theorem runWritesIn_bind {x : RunM σ T α} {f : α → RunM σ T β} {W V : σ → Set L}
    (hx : RunWritesIn x W) (hf : ∀ a, RunWritesIn (f a) V)
    (hV : ∀ s t a s' t', x.run (s, t) = some (a, (s', t')) → V s' ⊆ W s) :
    RunWritesIn (x >>= f) W :=
  fun s t b s'' t'' hr =>
    runWritesUnder_bind (P := fun _ => True) (Q := fun _ _ => True) (hx.under _)
      (fun a => (hf a).under _) (fun s t a s' t' _ h => ⟨trivial, hV s t a s' t' h⟩)
      s t b s'' t'' trivial hr

/-- Sequencing with constant write sets: the sequence writes in their union. -/
theorem runWritesIn_bind_const {x : RunM σ T α} {f : α → RunM σ T β} {A B : Set L}
    (hx : RunWritesIn x (fun _ => A)) (hf : ∀ a, RunWritesIn (f a) (fun _ => B)) :
    RunWritesIn (x >>= f) (fun _ => A ∪ B) :=
  runWritesIn_bind (runWritesIn_mono hx fun _ => Set.subset_union_left)
    (fun a => runWritesIn_mono (hf a) fun _ => Set.subset_union_right)
    (fun _ _ _ _ _ _ => subset_rfl)

end Writes

/-! ## The frame condition of the meet frame -/

section Frame

variable {σ T α : Type u} {L : Type v} [Footprinted σ L]

/-- **The frame condition from a write set under a precondition.** If the runs of `x` from `P`
    write in `W`, and every state of the guard `G` satisfies `P` and has a write set disjoint
    from the footprint of `F`, then `x` frames the predicate of `F` under `G`. -/
theorem frames_meet_of_writesUnder {x : RunM σ T α} {P G : σ × T → Prop} {W : σ → Set L}
    (hW : RunWritesUnder x P W) (F : SAssert σ L)
    (hG : ∀ st, G st → P st ∧ Disjoint (W st.1) F.fp) :
    WP.Frames meet x (fun st : σ × T => F.holds st.1) G where
  op_wp_le_wp_op Q E := by
    intro st
    simp only [meet_apply]
    rw [wp_apply_run, wp_apply_run]
    intro h
    have hg : G st := Lean.Order.meet_le_left (G st) _ h
    have h' := Lean.Order.meet_le_right (G st) _ h
    have hf : F.holds st.1 := Lean.Order.meet_le_left (F.holds st.1) _ h'
    have hwp := Lean.Order.meet_le_right (F.holds st.1) _ h'
    cases hrun : x.run st with
    | none => simpa [hrun, FrameOp.pointwise, FrameOp.ignore] using hwp
    | some r =>
      obtain ⟨a, st'⟩ := r
      simp only [hrun, meet_apply] at hwp ⊢
      have hf' : F.holds st'.1 := F.supp _ _
        (agreeOn_anti (Set.subset_compl_iff_disjoint_left.mpr (hG st hg).2)
          (hW st.1 st.2 a st'.1 st'.2 (hG st hg).1 hrun)) hf
      exact Lean.Order.le_meet (α := Prop) _ _ _ (fun _ => hf') (fun h => h) hwp

/-- The frame condition from a write set of all runs. -/
theorem frames_meet_of_writes {x : RunM σ T α} {G : σ × T → Prop} {W : σ → Set L}
    (hW : RunWritesIn x W) (F : SAssert σ L) (hF : ∀ st, G st → Disjoint (W st.1) F.fp) :
    WP.Frames meet x (fun st : σ × T => F.holds st.1) G :=
  frames_meet_of_writesUnder (hW.under fun _ => True) F fun st h => ⟨trivial, hF st h⟩

/-- The frame condition under the guard that `vcgen` emits, which pins the state `s`: the
    write condition and the disjointness are needed at `s` only. -/
theorem frames_meet_of_writesAt {x : RunM σ T α} {P : σ × T → Prop} {W : σ → Set L}
    (hW : RunWritesUnder x P W) (F : SAssert σ L) (s : σ × T) (hP : P s)
    (hd : Disjoint (W s.1) F.fp) :
    WP.Frames meet x (fun st : σ × T => F.holds st.1)
      (fun u => Lean.Order.meet ⌜u = s⌝ Lean.Order.top) :=
  frames_meet_of_writesUnder hW F fun st h => by
    have he : st = s := by simpa using h
    exact he ▸ ⟨hP, hd⟩

end Frame

/-- `frames_writes hW F [lemmas]` closes a goal `WP.Frames meet x (fun st => F.holds st.1) G`
    from `hW : RunWritesIn x W`, proving the disjointness of `W` and `F.fp` by `simp` with the
    given lemmas. -/
macro "frames_writes " hW:term:max ppSpace F:term:max
    " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| exact frames_meet_of_writes $hW $F (fun _ _ => by simp [$ls,*]))

/-! ## Write sets of the address machine -/

section AddrMachine

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (write64 read64 write64_of_not_inRange)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr

variable {frame : String → Option (BitVec 64)} {c : Lcmd} {k : Nat}

/-- A run of `execAM` that succeeds starts at the program counter `k` and takes the step of
    `stepI`. -/
theorem execAM_run_eq_some {i : LinstrR} {st st' : (LstateA × Bool) × List Nat} {a : Unit}
    (h : (execAM frame c k i).run st = some (a, st')) :
    st.1.1.reg.lpc = k ∧ stepI frame c k i st.1.1 st.1.2 = some st'.1 := by
  simp only [StateT.run, execAM] at h
  split at h
  · rename_i hpc
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact ⟨hpc, hp⟩
  · simp at h

/-- A write set of `execAM` from a write set of the step function. -/
theorem runWritesIn_execAM {i : LinstrR} {W : LstateA × Bool → Set Loc}
    (h : ∀ s zf s' zf', s.reg.lpc = k → stepI frame c k i s zf = some (s', zf') →
      AgreeOn (W (s, zf))ᶜ (s, zf) (s', zf')) :
    RunWritesIn (execAM frame c k i) W := by
  intro s t a s' t' hr
  obtain ⟨hk, hs⟩ := execAM_run_eq_some hr
  exact h s.1 s.2 s'.1 s'.2 hk hs

/-- A write set of `execAM` under a precondition `P` on which the step is the function `f`. -/
theorem runWritesUnder_execAM {i : LinstrR} {W : LstateA × Bool → Set Loc}
    (P : LstateA × Bool → Prop) (f : LstateA × Bool → LstateA × Bool)
    (h : ∀ s zf, s.reg.lpc = k → P (s, zf) → stepI frame c k i s zf = some (f (s, zf)))
    (hf : ∀ st, st.1.reg.lpc = k → P st → AgreeOn (W st)ᶜ st (f st)) :
    RunWritesUnder (execAM frame c k i) (fun st => P st.1) W := by
  intro s t a s' t' hP hr
  obtain ⟨hk, hs⟩ := execAM_run_eq_some hr
  have he : f s = s' := Option.some.inj ((h s.1 s.2 hk hP).symm.trans hs)
  exact he ▸ hf s hk hP

/-- Setting the program counter keeps every other location. -/
theorem agreeOn_setLpc (s : LstateA) (zf : Bool) (p : Nat) :
    AgreeOn ({Loc.pc} : Set Loc)ᶜ (s, zf) (s.setLpc p, zf) := by
  intro l hl
  cases l with
  | reg r => rfl
  | pc => exact absurd rfl hl
  | flag f => cases f <;> rfl
  | mem x => rfl

/-- A word store followed by the next program counter keeps the locations other than the
    program counter and the word. -/
theorem agreeOn_storeWord (s : LstateA) (zf : Bool) (p v : BitVec 64) :
    AgreeOn (insert Loc.pc (wordLocs p))ᶜ (s, zf)
      ({ s with reg := s.reg.nextPc, mem := write64 s.mem p v }, zf) := by
  intro l hl
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hl
  obtain ⟨hpc, hw⟩ := hl
  cases l with
  | reg r => rfl
  | pc => exact absurd rfl hpc
  | flag f => cases f <;> rfl
  | mem x =>
    change s.mem x = write64 s.mem p v x
    exact (write64_of_not_inRange _ _ _ _ fun hx => hw ⟨x, hx, rfl⟩).symm

/-- A register write followed by the next program counter keeps the locations other than the
    program counter and the register. -/
theorem agreeOn_setRegNext (s : LstateA) (zf : Bool) (D : String) {w : Nat} (v : BitVec w) :
    AgreeOn ({Loc.pc, Loc.reg D} : Set Loc)ᶜ (s, zf)
      ({ s with reg := (s.reg.setReg D v).nextPc }, zf) := by
  intro l hl
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hl
  obtain ⟨hpc, hD⟩ := hl
  cases l with
  | reg r =>
    change s.reg.lvm r = (s.reg.setReg D v).nextPc.lvm r
    simp only [LstateN.lvm_nextPc, LstateN.lvm_setReg]
    rw [ite_eq_right fun h : r = D => hD (h ▸ rfl)]
  | pc => exact absurd rfl hpc
  | flag f => cases f <;> rfl
  | mem x => rfl

/-- A label writes the program counter. -/
theorem runWritesIn_execAM_label (lk : LabelKind) (l : LLabel) :
    RunWritesIn (execAM frame c k (.Llabel lk l)) (fun _ => ({Loc.pc} : Set Loc)) :=
  runWritesIn_execAM fun s zf s' zf' _ h => by
    simp only [stepI, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact agreeOn_setLpc _ _ _

/-- A conditional jump writes the program counter. -/
theorem runWritesIn_execAM_cond (cc : String) (l : LLabel) :
    RunWritesIn (execAM frame c k (.Lcond (.reg cc) l)) (fun _ => ({Loc.pc} : Set Loc)) :=
  runWritesIn_execAM fun s zf s' zf' _ h => by
    simp only [stepI] at h
    split at h
    · split at h
      · obtain ⟨p, -, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        exact agreeOn_setLpc _ _ _
      · cases h
        exact agreeOn_setLpc _ _ _
    · simp at h

/-- The locations that the 64-bit move `MOV:64 n, S` writes: the program counter, and the word
    of the cell `n`, or the register `n` when `n` is no cell. -/
def movWrites (n : String) (st : LstateA × Bool) : Set Loc :=
  match cellParts? n with
  | some (B, off) =>
      insert Loc.pc (wordLocs ((st.1.reg.getW B 64).getD 0 + BitVec.ofNat 64 off))
  | none => {Loc.pc, Loc.reg n}

/-- The 64-bit move writes in `movWrites`. -/
theorem runWritesUnder_execAM_mov64 (n S : String) :
    RunWritesUnder (execAM frame c k (.Lopn [.reg n] "MOV:64" [.reg S]))
      (fun st => movOk frame n S st.1) (movWrites n) :=
  runWritesUnder_execAM (movOk frame n S) (movNext n S)
    (fun s zf _ h => stepI_mov64 frame c k n S s zf h) fun st _ _ => by
    unfold movWrites movNext
    rcases cellParts? n with _ | ⟨B, off⟩
    · rcases cellParts? S with _ | ⟨B, off⟩
      · exact agreeOn_setRegNext _ _ _ _
      · exact agreeOn_setRegNext _ _ _ _
    · exact agreeOn_storeWord _ _ _ _

/-- The cell store writes the program counter and the word of the cell. -/
theorem runWritesUnder_execAM_store64 (n S : String) :
    RunWritesUnder (execAM frame c k (.Lopn [.reg n] "STORE:64" [.reg S]))
      (fun st => (cellParts? n).isSome ∧ (st.1.1.reg.getW (cellBaseName n) 64).isSome ∧
        (st.1.1.reg.getW S 64).isSome)
      (fun st => insert Loc.pc (wordLocs
        ((st.1.reg.getW (cellBaseName n) 64).getD 0 + BitVec.ofNat 64 (cellOff n)))) := by
  intro s t a s' t' hP hr
  have hk := (execAM_run_eq_some hr).1
  obtain ⟨_, _, hr', hq⟩ := (triple_iff_run _ _ _).1
    (execAM_store64_spec frame c k n S
      (fun _ st => AgreeOn (insert Loc.pc (wordLocs
        ((s.1.reg.getW (cellBaseName n) 64).getD 0 + BitVec.ofNat 64 (cellOff n))))ᶜ s st.1) _)
    (s, t) ⟨⟨hk, hP⟩, agreeOn_storeWord _ _ _ _⟩
  cases hr.symm.trans hr'
  exact hq

/-- The cell load writes the program counter and the destination register. -/
theorem runWritesUnder_execAM_load64 (D n : String) :
    RunWritesUnder (execAM frame c k (.Lopn [.reg D] "LOAD:64" [.reg n]))
      (fun st => (cellParts? n).isSome ∧ (st.1.1.reg.getW (cellBaseName n) 64).isSome)
      (fun _ => ({Loc.pc, Loc.reg D} : Set Loc)) := by
  intro s t a s' t' hP hr
  have hk := (execAM_run_eq_some hr).1
  obtain ⟨_, _, hr', hq⟩ := (triple_iff_run _ _ _).1
    (execAM_load64_spec frame c k D n
      (fun _ st => AgreeOn ({Loc.pc, Loc.reg D} : Set Loc)ᶜ s st.1) _)
    (s, t) ⟨⟨hk, hP⟩, agreeOn_setRegNext _ _ _ _⟩
  cases hr.symm.trans hr'
  exact hq

end AddrMachine

/-! ## Example: `vcgen frames` as a call rule -/

namespace FrameExample

/-- Runs over a memory `Nat → Nat` with the trace of the written addresses. -/
private abbrev MemM : Type → Type := RunM (Nat → Nat) (List Nat)

/-- The write of `v` at the address `a`. -/
private def wr (a v : Nat) : MemM Unit :=
  modify fun st => (Function.update st.1 a v, st.2 ++ [a])

/-- The contract-style specification of the write. -/
private theorem wr_spec (a v : Nat) : ⦃fun _ => True⦄ wr a v ⦃fun _ st => st.1 a = v⦄ := by
  refine (triple_iff_run _ _ _).2 fun st _ => ⟨(), _, rfl, ?_⟩
  simp

/-- The write at `a` writes in `{a}`. -/
private theorem runWritesIn_wr (a v : Nat) :
    RunWritesIn (wr a v) (fun _ => ({a} : Set Nat)) := by
  intro s t u s' t' h
  cases h
  intro l hl
  exact (Function.update_of_ne hl v s).symm

/-- The cell `a` holds `v`. -/
private def cell (a v : Nat) : SAssert (Nat → Nat) Nat where
  fp := {a}
  holds s := s a = v
  supp _ _ h hs := (h a rfl).symm.trans hs

attribute [local spec] wr_spec

/-- Two writes, each framing the cell `1`: the specification of the write is used as a call
    rule, and the two frame conditions are closed from the write sets. -/
example : ⦃fun st => st.1 1 = 7⦄ (do wr 0 5; wr 2 6 : MemM Unit)
    ⦃fun _ st => st.1 1 = 7 ∧ st.1 2 = 6⦄ := by
  vcgen frames
  | wr a v => fun st => (cell 1 7).holds st.1
  | wr a v => fun st => (cell 1 7).holds st.1
  case vc1 => frames_writes (runWritesIn_wr 0 5) (cell 1 7) [cell]
  case vc2 => frames_writes (runWritesIn_wr 2 6) (cell 1 7) [cell]
  all_goals grind [cell]

/-- The same proof with the write condition taken under a precondition on the state pinned by
    the guard of the first call. -/
example : ⦃fun st => st.1 1 = 7⦄ (do wr 0 5; wr 2 6 : MemM Unit)
    ⦃fun _ st => st.1 1 = 7 ∧ st.1 2 = 6⦄ := by
  vcgen frames
  | wr a v => fun st => (cell 1 7).holds st.1
  | wr a v => fun st => (cell 1 7).holds st.1
  case vc1 s hs =>
    exact frames_meet_of_writesAt ((runWritesIn_wr 0 5).under fun st => st.1 1 = 7)
      (cell 1 7) s hs (by simp [cell])
  case vc2 => frames_writes (runWritesIn_wr 2 6) (cell 1 7) [cell]
  all_goals grind [cell]

end FrameExample

end CatCrypt.Crypto.SecureCompilation.SepLogic.VC
