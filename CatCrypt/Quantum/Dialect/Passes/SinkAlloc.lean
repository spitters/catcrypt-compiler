/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Traits
public import CatCrypt.Quantum.Dialect.Cancel

/-!
# Sinking allocations to their first use

A pass over `Prog O` for every alphabet with traits: an operation that allocates one qubit from
no operand is moved down the top-level sequence to just before the first operation that reads or
defines its value, the first other allocation, or the first conditional or loop. Allocations
keep their relative order, and no allocation enters an arm or a loop body. The pass changes no
cost component other than the width, and it does not raise the peak number of live qubit values
of a linear program.

## Main definitions

* `sinkable`: the operation allocates one qubit from no operand.
* `insertAt`: an allocation placed before the first operation that needs it.
* `sinkAlloc`: every allocation of the top-level sequence moved to its first use.
* `probeJoin`, `probePeak`: programs on which linearity and the peak are checked by evaluation.

## Main results

* `Prog.resGo_sinkAlloc`: the pass keeps the cost components of the operations.
* `linGo_peak_insertAt`, `linGo_insertAt`, `peakGo_insertAt_le`: an inserted allocation keeps the
  linear-use check, with a related end state, and does not raise the peak.
* `linGo_sinkAlloc`, `linear_sinkAlloc`: the pass keeps linearity, with the same classical scope.
* `peakGo_sinkAlloc_le`, `peakLive_sinkAlloc_le`: the pass does not raise the peak of live qubit
  values of a linear program.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

variable {O : Type}

/-- The operation allocates one qubit from no operand. -/
def sinkable [OpSig O] [OpTraits O] (o : O) (ins outs : List ℕ) : Bool :=
  OpTraits.allocs o && ins.isEmpty && (OpSig.ins o).isEmpty &&
    OpSig.outs o == [.qubit] && outs.length == 1

/-- The operation `o` defining `v`, placed before the first operation that reads `v`, defines
    it or allocates, and before the first conditional or loop. -/
def insertAt [OpTraits O] (o : O) (v : ℕ) : Prog O → Prog O
  | .op o' ins outs k =>
      if v ∈ ins ∨ v ∈ outs ∨ OpTraits.allocs o' = true then .op o [] [v] (.op o' ins outs k)
      else .op o' ins outs (insertAt o v k)
  | p => .op o [] [v] p

/-- Every allocation of the top-level sequence moved to its first use. -/
def sinkAlloc [OpSig O] [OpTraits O] : Prog O → Prog O
  | .op o ins outs k =>
      if sinkable o ins outs then insertAt o (outs.headD 0) (sinkAlloc k)
      else .op o ins outs (sinkAlloc k)
  | p => p

/-- An operation that the pass moves has no operand and the one result `outs.headD 0`. -/
theorem sinkable_eq [OpSig O] [OpTraits O] {o : O} {ins outs : List ℕ}
    (h : sinkable o ins outs = true) :
    OpTraits.allocs o = true ∧ ins = [] ∧ OpSig.ins o = [] ∧ OpSig.outs o = [.qubit] ∧
      outs = [outs.headD 0] := by
  simp only [sinkable, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  match outs, h5 with
  | [v], _ => rfl

/-! ### Cost components -/

/-- `Res.add` is left commutative. -/
theorem Res.add_left_comm (a b c : Res) : a.add (b.add c) = b.add (a.add c) := by
  cases a; cases b; cases c
  simp only [Res.add, Nat.add_left_comm, max_left_comm]

/-- The components of a program with an inserted operation are those of the operation added to
    those of the program. -/
theorem Prog.resGo_insertAt [OpTraits O] (cost : O → Res) (o : O) (v : ℕ) (k : Prog O) :
    Prog.resGo cost (insertAt o v k) = (cost o).add (Prog.resGo cost k) := by
  induction k with
  | done => rfl
  | op o' ins outs k ih =>
    simp only [insertAt]
    split
    · rfl
    · simp only [Prog.resGo, ih, Res.add_left_comm]
  | ifBit b t e js k => rfl
  | whileBit g b body cs k => rfl

/-- **Sinking allocations keeps the cost components** of the operations, the Toffoli count
    among them. -/
theorem Prog.resGo_sinkAlloc [OpSig O] [OpTraits O] (cost : O → Res) (p : Prog O) :
    Prog.resGo cost (sinkAlloc p) = Prog.resGo cost p := by
  induction p with
  | done => rfl
  | op o ins outs k ih =>
    simp only [sinkAlloc]
    split
    · rw [Prog.resGo_insertAt, ih]
      rfl
    · simp only [Prog.resGo, ih]
  | ifBit b t e js k => rfl
  | whileBit g b body cs k => rfl

/-! ### Linearity -/

/-- `LinRel` along the identity is transitive. -/
theorem LinRel.trans_id {a b c : LinSt} (h₁ : LinRel id a b) (h₂ : LinRel id b c) :
    LinRel id a c := by
  refine ⟨?_, ?_, ?_, ?_, h₁.sub, h₁.into, ?_, h₁.clsd⟩
  · grind [LinRel.live]
  · exact fun y hy => h₂.defd _ (h₁.defd y hy)
  · grind [LinRel.new]
  · grind
  · rw [h₂.cls, h₁.cls]
    simp

/-- The end state of a check is related to itself. -/
theorem LinRel.of_linGo [OpSig O] {p : Prog O} {l l' : LinSt} (hs : ∀ x ∈ l.live, x ∈ l.defd)
    (hc : ∀ x ∈ l.cls, x.1 ∈ l.defd) (h : linGo l p = some l') : LinRel id l' l' :=
  LinRel.rfl_id (linGo_live_sub hs h) (linGo_cls_defd hc h)

/-- The side conditions of the check at an operation. -/
theorem linGo_op_ok [OpSig O] {l l' : LinSt} {o : O} {ins outs : List ℕ} {k : Prog O}
    (h : linGo l (.op o ins outs k) = some l') :
    OpSig.ok o = true ∧ ins.length = (OpSig.ins o).length ∧
      outs.length = (OpSig.outs o).length ∧ clsOk l.cls (OpSig.ins o) ins = true := by
  simp only [linGo, Option.ite_none_right_eq_some] at h
  exact h.1

/-- The check at an operation from the states of its use and definition. -/
theorem linGo_op_of [OpSig O] {l l₁ l₂ : LinSt} {o : O} {ins outs : List ℕ} {k : Prog O}
    (hk : OpSig.ok o = true) (hi : ins.length = (OpSig.ins o).length)
    (ho : outs.length = (OpSig.outs o).length) (hc : clsOk l.cls (OpSig.ins o) ins = true)
    (hu : l.use (ofTy .qubit (OpSig.ins o) ins) = some l₁)
    (hd : l₁.define outs (ofTy .qubit (OpSig.outs o) outs) = some l₂) :
    linGo l (.op o ins outs k) =
      linGo ⟨l₂.live, l₂.defd, clsOf (OpSig.outs o) outs ++ l₂.cls⟩ k := by
  simp [linGo, hk, hi, ho, hc, hu, hd]

/-- States with the same members of the live and defined lists and the same scope are related
    along the identity. -/
theorem LinRel.of_perm {a b : LinSt} (hl : ∀ x, x ∈ a.live ↔ x ∈ b.live)
    (hd : ∀ x, x ∈ a.defd ↔ x ∈ b.defd) (hc : a.cls = b.cls) (hs : ∀ y ∈ a.live, y ∈ a.defd)
    (hcd : ∀ x ∈ a.cls, x.1 ∈ a.defd) : LinRel id a b := by
  refine ⟨?_, ?_, ?_, ?_, hs, ?_, by simp [hc], hcd⟩
  · grind
  · grind
  · grind
  · grind
  · grind

/-- The check at an allocation of one qubit from no operand. -/
theorem linGo_alloc [OpSig O] {o : O} {v : ℕ} (hi : OpSig.ins o = [])
    (ho : OpSig.outs o = [.qubit]) {l l' : LinSt} (k : Prog O)
    (h : linGo l (.op o [] [v] k) = some l') :
    v ∉ l.defd ∧ linGo ⟨v :: l.live, v :: l.defd, l.cls⟩ k = some l' := by
  obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
  simp only [hi, ho] at hu hd hk
  have e1 := LinSt.use_eq hu
  obtain ⟨e2, -, hn⟩ := LinSt.define_eq hd
  subst e1 e2
  simp_all [ofTy, clsOf]

/-- The check at an allocation of one qubit from no operand, from a state where its value is
    new. -/
theorem linGo_alloc_eq [OpSig O] {o : O} {v : ℕ} (hk : OpSig.ok o = true)
    (hi : OpSig.ins o = []) (ho : OpSig.outs o = [.qubit]) {l : LinSt} (hv : v ∉ l.defd)
    (k : Prog O) :
    linGo l (.op o [] [v] k) = linGo ⟨v :: l.live, v :: l.defd, l.cls⟩ k := by
  simp [linGo, hk, hi, ho, ofTy, clsOf, clsOk, LinSt.use, LinSt.define, hv]

/-- The number of qubit values among `vs` at the types `tys`. -/
private theorem ofTy_length {tys : List Ty} {vs : List ℕ} (h : vs.length = tys.length) :
    (ofTy .qubit tys vs).length = nQ tys := by
  induction tys generalizing vs with
  | nil => simp [ofTy, nQ]
  | cons t tys ih =>
    cases vs with
    | nil => simp at h
    | cons x vs =>
      have := ih (vs := vs) (by simpa using h)
      by_cases ht : t = .qubit <;> simp_all [ofTy, nQ]

/-- The values of a duplicate-free list that lie in a list leave it when they are filtered out. -/
theorem length_filter_notin_add {U L : List ℕ} (hn : U.Nodup) (hs : ∀ u ∈ U, u ∈ L) :
    (L.filter (· ∉ U)).length + U.length ≤ L.length := by
  have h1 := List.length_eq_length_filter_add (l := L) (fun x => decide (x ∈ U))
  have h2 : U.length ≤ (L.filter (fun x => decide (x ∈ U))).length :=
    (hn.subperm (fun u hu => List.mem_filter.mpr ⟨hs u hu, by simpa using hu⟩)).length_le
  simp only [decide_not]
  omega

/-- The peak after an allocation of one qubit from no operand. -/
theorem peakGo_alloc [OpSig O] {o : O} {v : ℕ} (hi : OpSig.ins o = [])
    (ho : OpSig.outs o = [.qubit]) (c : ℕ) (X : Prog O) :
    peakGo c (.op o [] [v] X) = max c (peakGo (c + 1) X) := by
  simp [peakGo, hi, ho, nQ]

/-- The check at an operation, with the effect of the operation on the number of live values. -/
theorem linGo_op_len [OpSig O] {l l' : LinSt} {o : O} {ins outs : List ℕ} {k : Prog O}
    (h : linGo l (.op o ins outs k) = some l') :
    ∃ s, linGo l (.op o ins outs .done) = some s ∧ linGo s k = some l' ∧
      nQ (OpSig.ins o) ≤ l.live.length ∧
        s.live.length + nQ (OpSig.ins o) ≤ l.live.length + nQ (OpSig.outs o) := by
  obtain ⟨hok, hil, hol, hco⟩ := linGo_op_ok h
  obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
  have hU : (ofTy .qubit (OpSig.ins o) ins).Nodup ∧
      ∀ u ∈ ofTy .qubit (OpSig.ins o) ins, u ∈ l.live := by
    unfold LinSt.use at hu
    split_ifs at hu with hc'
    simpa using hc'
  have h1 := length_filter_notin_add hU.1 hU.2
  have h2 := ofTy_length (tys := OpSig.ins o) (vs := ins) hil
  have h3 := ofTy_length (tys := OpSig.outs o) (vs := outs) hol
  have e1 := LinSt.use_eq hu
  obtain ⟨e2, -, -⟩ := LinSt.define_eq hd
  subst e1 e2
  refine ⟨⟨_, _, clsOf (OpSig.outs o) outs ++ _⟩, ?_, hk, ?_, ?_⟩
  · rw [linGo_op_of hok hil hol hco hu hd]
    rfl
  · omega
  · simp only [List.length_append]
    omega

/-- **Insertion keeps linearity and does not raise the peak**: the check of the allocation moved
    down succeeds where that of the allocation in place does, with a related end state, and the
    peak is at most that of the allocation in place. -/
theorem linGo_peak_insertAt [OpSig O] [OpTraits O] {o : O} {v : ℕ} (hk : OpSig.ok o = true)
    (hi : OpSig.ins o = []) (ho : OpSig.outs o = [.qubit]) (K : Prog O) :
    ∀ {l l' : LinSt}, linGo l (.op o [] [v] K) = some l' → (∀ x ∈ l.live, x ∈ l.defd) →
      (∀ x ∈ l.cls, x.1 ∈ l.defd) →
      ∃ l'', linGo l (insertAt o v K) = some l'' ∧ LinRel id l' l'' ∧
        ∀ c, l.live.length ≤ c → peakGo c (insertAt o v K) ≤ max c (peakGo (c + 1) K) := by
  induction K with
  | op o' ins outs K' ih =>
    intro l l' h hs hc
    simp only [insertAt]
    split
    · exact ⟨l', h, LinRel.of_linGo hs hc h, fun c _ => (peakGo_alloc hi ho c _).le⟩
    · rename_i hn
      rcases l with ⟨L, D, C⟩
      dsimp only at hs hc
      obtain ⟨hal, hl⟩ := linGo_alloc hi ho _ h
      obtain ⟨hok, hil, hol, hco⟩ := linGo_op_ok hl
      obtain ⟨l₁, l₂, hu, hd, hkk⟩ := linGo_op hl
      have hvU : v ∉ ofTy .qubit (OpSig.ins o') ins := fun hm =>
        hn (Or.inl ((ofTy_sublist _ _ _).subset hm))
      have hvo : v ∉ outs := fun hm => hn (Or.inr (Or.inl hm))
      have e1 := LinSt.use_eq hu
      obtain ⟨e2, hnd, hnew⟩ := LinSt.define_eq hd
      have hUc : (ofTy .qubit (OpSig.ins o') ins).Nodup ∧
          ∀ u ∈ ofTy .qubit (OpSig.ins o') ins, u ∈ v :: L := by
        unfold LinSt.use at hu
        split_ifs at hu with hc'
        simpa using hc'
      have hUL : ∀ u ∈ ofTy .qubit (OpSig.ins o') ins, u ∈ L := fun u hu' =>
        (List.mem_cons.mp (hUc.2 u hu')).resolve_left fun e => hvU (e ▸ hu')
      have hu' : (⟨L, D, C⟩ : LinSt).use (ofTy .qubit (OpSig.ins o') ins) =
          some ⟨L.filter (· ∉ ofTy .qubit (OpSig.ins o') ins), D, C⟩ := by
        simp only [LinSt.use, hUc.1, true_and, List.all_eq_true, decide_eq_true_eq]
        split
        · rfl
        · grind
      have hd' : (⟨L.filter (· ∉ ofTy .qubit (OpSig.ins o') ins), D, C⟩ : LinSt).define outs
          (ofTy .qubit (OpSig.outs o') outs) = some ⟨ofTy .qubit (OpSig.outs o') outs ++
            L.filter (· ∉ ofTy .qubit (OpSig.ins o') ins), outs ++ D, C⟩ := by
        simp only [LinSt.define, hnd, true_and]
        grind
      have hS := linGo_op_of (l := ⟨L, D, C⟩) (k := insertAt o v K') hok hil hol hco hu' hd'
      subst e1
      subst e2
      have hQ : ∀ x ∈ ofTy .qubit (OpSig.outs o') outs, x ∈ outs := fun x hx =>
        (ofTy_sublist _ _ _).subset hx
      have hcl : ∀ x ∈ clsOf (OpSig.outs o') outs, x.1 ∈ outs := fun x hx =>
        (List.of_mem_zip (mem_clsOf hx)).1
      have hLf : List.filter (fun x => decide (x ∉ ofTy .qubit (OpSig.ins o') ins)) (v :: L) =
          v :: List.filter (fun x => decide (x ∉ ofTy .qubit (OpSig.ins o') ins)) L :=
        List.filter_cons_of_pos (by simpa using hvU)
      dsimp only at hkk
      rw [hLf] at hkk
      have hrel : LinRel id ⟨ofTy .qubit (OpSig.outs o') outs ++ v :: List.filter
            (fun x => decide (x ∉ ofTy .qubit (OpSig.ins o') ins)) L, outs ++ v :: D,
            clsOf (OpSig.outs o') outs ++ C⟩
          ⟨v :: (ofTy .qubit (OpSig.outs o') outs ++ List.filter
            (fun x => decide (x ∉ ofTy .qubit (OpSig.ins o') ins)) L), v :: (outs ++ D),
            clsOf (OpSig.outs o') outs ++ C⟩ := by
        refine LinRel.of_perm ?_ ?_ rfl ?_ ?_
        · grind
        · grind
        · grind
        · grind
      obtain ⟨l₁', hk₁, hr₁⟩ := linGo_substV (σ := id) K' hrel hkk
      rw [substV_id] at hk₁
      have hv' : v ∉ (⟨ofTy .qubit (OpSig.outs o') outs ++ List.filter
            (fun x => decide (x ∉ ofTy .qubit (OpSig.ins o') ins)) L, outs ++ D,
            clsOf (OpSig.outs o') outs ++ C⟩ : LinSt).defd := by grind
      have hA := linGo_alloc_eq hk hi ho hv' K'
      obtain ⟨l'', hl'', hr'', hp⟩ := ih (l := ⟨ofTy .qubit (OpSig.outs o') outs ++ List.filter
            (fun x => decide (x ∉ ofTy .qubit (OpSig.ins o') ins)) L, outs ++ D,
            clsOf (OpSig.outs o') outs ++ C⟩) (l' := l₁') (hA.trans hk₁) (by grind)
        (by grind)
      refine ⟨l'', by rw [hS]; exact hl'', hr₁.trans_id hr'', ?_⟩
      intro c hc'
      have hc'' : L.length ≤ c := hc'
      have hUlen := (hUc.1.subperm hUL).length_le
      have hfl := length_filter_notin_add hUc.1 hUL
      have hUn := ofTy_length (tys := OpSig.ins o') (vs := ins) hil
      have hQn := ofTy_length (tys := OpSig.outs o') (vs := outs) hol
      have hb := hp (c - nQ (OpSig.ins o') + nQ (OpSig.outs o'))
        (by simp only [List.length_append]; omega)
      have e : c + 1 - nQ (OpSig.ins o') + nQ (OpSig.outs o') =
          c - nQ (OpSig.ins o') + nQ (OpSig.outs o') + 1 := by omega
      have h5 := le_peakGo K' (c - nQ (OpSig.ins o') + nQ (OpSig.outs o') + 1)
      simp only [peakGo]
      rw [e]
      omega
  | _ =>
    intro l l' h hs hc
    exact ⟨l', h, LinRel.of_linGo hs hc h, fun c _ => (peakGo_alloc hi ho c _).le⟩

/-- **Insertion keeps linearity**: the check of the allocation moved down succeeds where that of
    the allocation in place does, with a related end state. -/
theorem linGo_insertAt [OpSig O] [OpTraits O] {o : O} {v : ℕ} (hk : OpSig.ok o = true)
    (hi : OpSig.ins o = []) (ho : OpSig.outs o = [.qubit]) (K : Prog O) {l l' : LinSt}
    (h : linGo l (.op o [] [v] K) = some l') (hs : ∀ x ∈ l.live, x ∈ l.defd)
    (hc : ∀ x ∈ l.cls, x.1 ∈ l.defd) :
    ∃ l'', linGo l (insertAt o v K) = some l'' ∧ LinRel id l' l'' := by
  obtain ⟨l'', h1, h2, -⟩ := linGo_peak_insertAt hk hi ho K h hs hc
  exact ⟨l'', h1, h2⟩

/-- **Insertion does not raise the peak** of live qubit values. -/
theorem peakGo_insertAt_le [OpSig O] [OpTraits O] {o : O} {v : ℕ} (hk : OpSig.ok o = true)
    (hi : OpSig.ins o = []) (ho : OpSig.outs o = [.qubit]) (K : Prog O) {l l' : LinSt}
    (h : linGo l (.op o [] [v] K) = some l') (hs : ∀ x ∈ l.live, x ∈ l.defd)
    (hc : ∀ x ∈ l.cls, x.1 ∈ l.defd) {c : ℕ} (hl : l.live.length ≤ c) :
    peakGo c (insertAt o v K) ≤ max c (peakGo (c + 1) K) := by
  obtain ⟨l'', -, -, h3⟩ := linGo_peak_insertAt hk hi ho K h hs hc
  exact h3 c hl

/-- The pass keeps the linear-use check, with a related end state, and does not raise the peak. -/
theorem sinkAlloc_spec [OpSig O] [OpTraits O] (p : Prog O) :
    ∀ {l l' : LinSt}, linGo l p = some l' → (∀ x ∈ l.live, x ∈ l.defd) →
      (∀ x ∈ l.cls, x.1 ∈ l.defd) →
      ∃ l'', linGo l (sinkAlloc p) = some l'' ∧ LinRel id l' l'' ∧
        ∀ c, l.live.length ≤ c → peakGo c (sinkAlloc p) ≤ peakGo c p := by
  induction p with
  | op o ins outs k ih =>
    intro l l' h hs hc
    obtain ⟨s, hs1, hs2, ha, hb⟩ := linGo_op_len h
    by_cases hsk : sinkable o ins outs = true
    · obtain ⟨hal, rfl, hi, ho, hout⟩ := sinkable_eq hsk
      obtain ⟨v, rfl⟩ : ∃ v, outs = [v] := ⟨_, hout⟩
      obtain ⟨hok, -, -, -⟩ := linGo_op_ok h
      obtain ⟨hv, hl⟩ := linGo_alloc hi ho k h
      obtain ⟨l₁, hl₁, hr₁, hp₁⟩ := ih hl (fun x hx => by grind) (fun x hx => by grind)
      have hA := linGo_alloc_eq hok hi ho hv (sinkAlloc k)
      obtain ⟨l'', hl'', hr'', hp''⟩ :=
        linGo_peak_insertAt hok hi ho (sinkAlloc k) (hA.trans hl₁) hs hc
      refine ⟨l'', ?_, hr₁.trans_id hr'', ?_⟩
      · simp only [sinkAlloc, hsk, List.headD_cons, ↓reduceIte]
        exact hl''
      · intro c hc'
        simp only [sinkAlloc, hsk, List.headD_cons, ↓reduceIte]
        have h1 := hp'' c hc'
        have h2 := hp₁ (c + 1) (by simp only [List.length_cons]; omega)
        rw [peakGo_alloc hi ho]
        omega
    · obtain ⟨l₁, hl₁, hr₁, hp₁⟩ :=
        ih hs2 (linGo_live_sub hs hs1) (linGo_cls_defd hc hs1)
      refine ⟨l₁, ?_, hr₁, ?_⟩
      · simp only [sinkAlloc, hsk, Bool.false_eq_true, ↓reduceIte]
        rw [linGo_op_cont, hs1]
        exact hl₁
      · intro c hc'
        simp only [sinkAlloc, hsk, Bool.false_eq_true, ↓reduceIte]
        have h1 := hp₁ (c - nQ (OpSig.ins o) + nQ (OpSig.outs o)) (by omega)
        simp only [peakGo]
        omega
  | _ =>
    intro l l' h hs hc
    exact ⟨l', h, LinRel.of_linGo hs hc h, fun c _ => le_rfl⟩

/-- **Sinking allocations keeps linearity**, with the same classical scope: the check of the
    program with moved allocations succeeds from the same state, with a related end state. -/
theorem linGo_sinkAlloc [OpSig O] [OpTraits O] (p : Prog O) {l l' : LinSt}
    (h : linGo l p = some l') (hs : ∀ x ∈ l.live, x ∈ l.defd)
    (hc : ∀ x ∈ l.cls, x.1 ∈ l.defd) :
    ∃ l'', linGo l (sinkAlloc p) = some l'' ∧ LinRel id l' l'' := by
  obtain ⟨l'', h1, h2, -⟩ := sinkAlloc_spec p h hs hc
  exact ⟨l'', h1, h2⟩

/-- A linear program stays linear after sinking its allocations. -/
theorem linear_sinkAlloc [OpSig O] [OpTraits O] {p : Prog O} (h : Linear p) :
    Linear (sinkAlloc p) := by
  obtain ⟨l', hl⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨l'', h1, -⟩ := linGo_sinkAlloc p hl (by simp) (by simp)
  simp [Linear, h1]

/-- **Sinking allocations does not raise the peak** of live qubit values of a linear program,
    from a state with at most `c` live values. -/
theorem peakGo_sinkAlloc_le [OpSig O] [OpTraits O] (p : Prog O) {l l' : LinSt}
    (h : linGo l p = some l') (hs : ∀ x ∈ l.live, x ∈ l.defd)
    (hc : ∀ x ∈ l.cls, x.1 ∈ l.defd) {c : ℕ} (hl : l.live.length ≤ c) :
    peakGo c (sinkAlloc p) ≤ peakGo c p := by
  obtain ⟨-, -, -, h3⟩ := sinkAlloc_spec p h hs hc
  exact h3 c hl

/-- The peak of live qubit values of a linear program does not rise. -/
theorem peakLive_sinkAlloc_le [OpSig O] [OpTraits O] {p : Prog O} (h : Linear p) :
    peakLive (sinkAlloc p) ≤ peakLive p := by
  obtain ⟨l', hl⟩ := Option.isSome_iff_exists.mp h
  exact peakGo_sinkAlloc_le p hl (by simp) (by simp) (by simp)

/-! ### Checks on small programs -/

/-- A qubit allocated before a measurement and a conditional whose arm result is joined: the
    allocation moves to the conditional. -/
def probeJoin : Prog QOp :=
  .op .alloc [] [1] <| .op .alloc [] [0] <| .op .measure [1] [2, 3] <|
    .ifBit 3 (.op (.gate 1 (.x 0)) [0] [4] .done) .done [⟨.qubit, 5, 4, 0⟩] .done

/-- A qubit allocated before the release of another qubit: sinking it lowers the peak. -/
def probePeak : Prog QOp :=
  .op .alloc [] [1] <| .op .alloc [] [0] <| .op .release [1] [] <|
    .op (.gate 1 (.x 0)) [0] [2] <| .op .release [2] [] .done

example : Linear probeJoin ∧ Linear (sinkAlloc probeJoin) := by decide +kernel

example : Linear probePeak ∧ Linear (sinkAlloc probePeak) := by decide +kernel

example : peakLive probePeak = 2 ∧ peakLive (sinkAlloc probePeak) = 1 := by decide +kernel

end CatCrypt.Quantum.Dialect
