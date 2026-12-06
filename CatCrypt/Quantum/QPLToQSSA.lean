/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPL
public import CatCrypt.Quantum.QuantumSSA

/-!
# QPL to QuantumSSA Lowering

Compilation pass from QPL (high-level quantum programs on `n` implicit qubits)
to QuantumSSA (A-normal form with explicit De Bruijn qubit variables).

## Design

QPL programs operate on `n` qubits implicitly via `Gate n`, whereas QuantumSSA
uses explicit typed variables in a De Bruijn context. The lowering:

1. Represents the `n` qubits as an initial context `List.replicate n .qubit`
2. Maps each `Gate n` to the corresponding `QOp` plus `letQ`/`letQ2` binding
3. Maps `meas i` to `letMeas` + `ifBit`
4. Maps `ret` to `QSProg.retN` on the current variables of all `n` wires
   (`envVars`), the QSSA form of MLIR's `return %qs`
5. Maps `fail` to `letDiscard` of every wire (`discardAll`) followed by
   `QSProg.fail`, the QSSA form of Catalyst's `dealloc_qb` before an abort

## Main definitions

* `lowerQPL` — the lowering of a QPL program on `n` qubits to a QuantumSSA program that returns
  the variables of all wires.
* `lowerAux` — the lowering in a context with a wire assignment; `envGate2`, `envMeas` update the
  assignment, `discardAll` discards every wire before an abort.

## Pipeline Position

```
QPL n α  ──lowerQPL──▶  QSProg Γ β  ──lowerToCircuit──▶  Circuit n
```

On measurement-free programs the lowering preserves the unitary-channel semantics:
`lowerQPL_unitaryDenote` (module `QPLToQSSASound`) states that `lowerQPL hn p`, under the identity
register allocation, denotes the channel of `p`.

## Key Challenge

Single-qubit gates consume one qubit from the context and produce a fresh one.
Two-qubit gates consume two and bind two fresh qubit variables. Measurement
consumes one qubit and binds an outcome bit and a post-measurement qubit. Each
operation extends the context, and the lowering carries the map from source
wires to their current variables (`lowerAux`'s environment, updated by
`envGate2` and `envMeas`).
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.QuantumSSA
open CatCrypt.Quantum.QPL (QPL XQPL)

noncomputable section

namespace CatCrypt.Quantum.QPLToQSSA

variable {n : ℕ}

/-! ## Section 1: Gate Translation -/

/-- Translate a single-qubit QPL gate to the corresponding QuantumSSA QOp.
    Returns `none` for two-qubit gates (CNOT, CZ). -/
def gateToQOp1 : Gate n → Option (QOp .qubit)
  | .H _    => some .hadamard
  | .X _    => some .pauliX
  | .Y _    => some .pauliY
  | .Z _    => some .pauliZ
  | .S _    => some .sGate
  | .T _    => some .tGate
  | .Tdg _  => some .tdg
  | .Rz _ θ => some (.rz θ)
  | .RzQ _ q => some (.rz q.toReal)
  | .CNOT _ _ => none
  | .CZ _ _   => none

/-- Translate a two-qubit QPL gate to the corresponding QuantumSSA QOp.
    Returns `none` for single-qubit gates. -/
def gateToQOp2 : Gate n → Option (QOp (.pair .qubit .qubit))
  | .CNOT _ _ => some .cnot
  | .CZ _ _   => some .cz
  | _         => none

/-- Extract the target qubit index of a single-qubit gate. -/
def gateTarget1 : Gate n → Option (Fin n)
  | .H i    => some i
  | .X i    => some i
  | .Y i    => some i
  | .Z i    => some i
  | .S i    => some i
  | .T i    => some i
  | .Tdg i  => some i
  | .Rz i _ => some i
  | .RzQ i _ => some i
  | .CNOT _ _ => none
  | .CZ _ _   => none

/-- Extract the (control, target) qubit indices of a two-qubit gate. -/
def gateTarget2 : Gate n → Option (Fin n × Fin n)
  | .CNOT c t => some (c, t)
  | .CZ c t   => some (c, t)
  | _         => none

/-! ## Section 2: Variable Construction -/

/-- The initial QuantumSSA context for an `n`-qubit QPL program:
    `[.qubit, .qubit, ..., .qubit]` (n times). -/
def initCtx (n : ℕ) : QCtx := List.replicate n QTy.qubit

/-- Build a `QVar` pointing to position `i` in a context of `n` qubits.
    This constructs the appropriate chain of `here`/`there` constructors. -/
def mkQubitVar : (i k : ℕ) → (h : i < k) → QVar (List.replicate k QTy.qubit) .qubit
  | 0, _ + 1, _ => .here
  | i + 1, k + 1, h => .there (mkQubitVar i k (by omega))

/-! ## Section 3: Lowering Individual Gates -/

/-- Result type for the general lowering: we produce a QSProg in some
    (possibly extended) context. The existential wraps the output context
    and type since gates change both. -/
structure LowerResult (n : ℕ) where
  /-- The output context (may differ from input due to measurements adding bits). -/
  ctx : QCtx
  /-- The output type. -/
  ty : QTy
  /-- The lowered program. -/
  prog : QSProg ctx ty

/-- Lower a QPL gate application to a QuantumSSA let-binding.

    For a single-qubit gate `G(i)`: emit `letQ G_op qᵢ (ret here)`.
    For a two-qubit gate `G(c,t)`: emit `letQ2 G_op qc qt` returning the pair
    of its two outputs. -/
def lowerGate (g : Gate n) (hn : 0 < n) : LowerResult n :=
  match g with
  | .H i =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ .hadamard (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .X i =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ .pauliX (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .Y i =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ .pauliY (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .Z i =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ .pauliZ (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .S i =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ .sGate (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .T i =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ .tGate (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .Tdg i =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ .tdg (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .Rz i θ =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ (.rz θ) (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .RzQ i q =>
    { ctx := initCtx n
      ty := .qubit
      prog := .letQ (.rz q.toReal) (mkQubitVar i.val n i.isLt) (.ret .here) }
  | .CNOT c t =>
    { ctx := initCtx n
      ty := .pair .qubit .qubit
      prog := .letQ2 .cnot (mkQubitVar c.val n c.isLt)
                           (mkQubitVar t.val n t.isLt)
                           (.retPair (.there .here) .here) }
  | .CZ c t =>
    { ctx := initCtx n
      ty := .pair .qubit .qubit
      prog := .letQ2 .cz (mkQubitVar c.val n c.isLt)
                         (mkQubitVar t.val n t.isLt)
                         (.retPair (.there .here) .here) }

/-! ## Section 4: Lowering QPL Programs -/

/-- A gate as a QuantumSSA operation with its operands: a single-qubit
    operation with its target wire (`Sum.inl`), or a two-qubit operation with
    its two wires (`Sum.inr`). -/
def gateQOp : Gate n → (QOp .qubit × Fin n) ⊕ (QOp (.pair .qubit .qubit) × Fin n × Fin n)
  | .H i      => .inl (.hadamard, i)
  | .X i      => .inl (.pauliX, i)
  | .Y i      => .inl (.pauliY, i)
  | .Z i      => .inl (.pauliZ, i)
  | .S i      => .inl (.sGate, i)
  | .T i      => .inl (.tGate, i)
  | .Tdg i    => .inl (.tdg, i)
  | .Rz i θ   => .inl (.rz θ, i)
  | .RzQ i q  => .inl (.rz q.toReal, i)
  | .CNOT c t => .inr (.cnot, c, t)
  | .CZ c t   => .inr (.cz, c, t)

/-- The wire environment after a two-qubit gate on wires `c` and `t`, in the
    context extended by the gate's two outputs: wire `t` is variable 0, wire
    `c` is variable 1, and every other wire is its previous variable shifted
    past the two binders. -/
def envGate2 {Γ : QCtx} (env : Fin n → QVar Γ .qubit) (c t : Fin n) :
    Fin n → QVar (.qubit :: .qubit :: Γ) .qubit :=
  Function.update (Function.update (fun j => .there (.there (env j))) c (.there .here))
    t .here

/-- The wire environment after a measurement of wire `i`, in the context
    extended by the outcome bit and the post-measurement qubit: wire `i` is
    variable 0 (the post-measurement qubit), and every other wire is its
    previous variable shifted past the two binders. -/
def envMeas {Γ : QCtx} (env : Fin n → QVar Γ .qubit) (i : Fin n) :
    Fin n → QVar (.qubit :: .bit :: Γ) .qubit :=
  Function.update (fun j => .there (.there (env j))) i .here

/-- The variables of all wires of an environment, wire `0` first. -/
def envVars {Γ : QCtx} : {n : ℕ} → (Fin n → QVar Γ .qubit) → QVars Γ (initCtx n)
  | 0, _ => .nil
  | _ + 1, env => .cons (env 0) (envVars fun j => env j.succ)

/-- Discard the variables of all wires of an environment, wire `0` first, then
    continue with `k`. -/
def discardAll {Γ : QCtx} {β : QTy} :
    {n : ℕ} → (Fin n → QVar Γ .qubit) → QSProg Γ β → QSProg Γ β
  | 0, _, k => k
  | _ + 1, env, k => .letDiscard (env 0) (discardAll (fun j => env j.succ) k)

/-- The De Bruijn indices of `envVars env` are those of `env 0, …, env (n - 1)`. -/
theorem envVars_indices {Γ : QCtx} :
    ∀ {n : ℕ} (env : Fin n → QVar Γ .qubit),
      (envVars env).indices = List.ofFn fun i => qvarIndex (env i)
  | 0, _ => rfl
  | _ + 1, env => by
    simp only [envVars, QVars.indices, List.ofFn_succ]
    exact congrArg _ (envVars_indices _)

/-- Lowering of a QPL program in a context `Γ`, where wire `i` of the source is
    the variable `env i`.

    * A single-qubit gate on wire `i` binds its result and rebinds wire `i` to
      it; the continuation is lowered in the extended context.
    * A two-qubit gate on wires `c`, `t` binds its two outputs and rebinds
      both wires to them (`envGate2`).
    * `ret` returns the variables of all wires (`envVars env`), so every
      wire, each post-measurement qubit included, is returned.
    * `fail` discards the variables of all wires (`discardAll env`) and then
      aborts with `QSProg.fail`, so every wire is consumed on the aborting path
      as well.
    * A measurement of wire `i` emits `letMeas`, rebinds wire `i` to the
      post-measurement qubit (`envMeas`), and branches with `ifBit` on the
      outcome bit into the lowerings of the two branches. -/
def lowerAux (hn : 0 < n) :
    (Γ : QCtx) → (Fin n → QVar Γ .qubit) → QPL n Unit → QSProg Γ (QTy.tuple (initCtx n))
  | _, env, .ret _ => .retN (envVars env)
  | Γ, env, .gate g k =>
    match gateQOp g with
    | .inl (op, i) =>
      .letQ op (env i)
        (lowerAux hn (.qubit :: Γ) (Function.update (fun j => .there (env j)) i .here) k)
    | .inr (op, c, t) =>
      .letQ2 op (env c) (env t) (lowerAux hn (.qubit :: .qubit :: Γ) (envGate2 env c t) k)
  | Γ, env, .meas i kt kf =>
    .letMeas (env i)
      (.ifBit (.there .here)
        (lowerAux hn (.qubit :: .bit :: Γ) (envMeas env i) kt)
        (lowerAux hn (.qubit :: .bit :: Γ) (envMeas env i) kf))
  | _, env, .fail => discardAll env .fail

/-- Lower a QPL program to a QuantumSSA program in the initial `n`-qubit
    context, in which wire `i` is the variable at De Bruijn index `i`; the
    program returns the `n`-tuple of the final variables of the wires. -/
def lowerQPL (hn : 0 < n) (p : QPL n Unit) : QSProg (initCtx n) (QTy.tuple (initCtx n)) :=
  lowerAux hn (initCtx n) (fun i => mkQubitVar i.val n i.isLt) p

/-! ## Section 5: Properties -/

/-- A gate classified as single-qubit has a single-qubit operation and target. -/
theorem gateQOp_isLeft {g : Gate n} (h : (gateQOp g).isLeft = true) :
    ∃ op i, gateQOp g = .inl (op, i) := by
  rcases hg : gateQOp g with ⟨op, i⟩ | x
  · exact ⟨op, i, rfl⟩
  · rw [hg] at h; simp at h

/-- The single-qubit operation of a gate translates back to a gate with the same
    unitary-channel denotation. -/
theorem gateQOp_inl (g : Gate n) (op : QOp .qubit) (i : Fin n)
    (h : gateQOp g = .inl (op, i)) :
    ∃ g', qopToGate1 op i = some g' ∧
      GateUnitarity.denoteGateU g' = GateUnitarity.denoteGateU g := by
  cases g <;> simp only [gateQOp, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, rfl, rfl⟩

/-- The two-qubit operation of a gate translates back to that gate. -/
theorem gateQOp_inr (g : Gate n) (op : QOp (.pair .qubit .qubit)) (c t : Fin n)
    (h : gateQOp g = .inr (op, c, t)) : qopToGate2 op c t = some g := by
  cases g <;> simp only [gateQOp, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> rfl

/-- `lowerAux` on a single-qubit gate. -/
theorem lowerAux_gate_inl (hn : 0 < n) {Γ : QCtx} (env : Fin n → QVar Γ .qubit)
    (g : Gate n) (k : QPL n Unit) {op : QOp .qubit} {i : Fin n}
    (hg : gateQOp g = .inl (op, i)) :
    lowerAux hn Γ env (.gate g k) = .letQ op (env i)
      (lowerAux hn (.qubit :: Γ) (Function.update (fun j => .there (env j)) i .here) k) := by
  simp only [lowerAux, hg]

/-- `lowerAux` on a two-qubit gate. -/
theorem lowerAux_gate_inr (hn : 0 < n) {Γ : QCtx} (env : Fin n → QVar Γ .qubit)
    (g : Gate n) (k : QPL n Unit) {op : QOp (.pair .qubit .qubit)} {c t : Fin n}
    (hg : gateQOp g = .inr (op, c, t)) :
    lowerAux hn Γ env (.gate g k) = .letQ2 op (env c) (env t)
      (lowerAux hn (.qubit :: .qubit :: Γ) (envGate2 env c t) k) := by
  simp only [lowerAux, hg]

/-- The lowering of a single gate produces a measurement-free program. -/
theorem lowerGate_isMeasFree (g : Gate n) (hn : 0 < n) :
    (lowerGate g hn).prog.isMeasFree := by
  cases g <;> simp [lowerGate, QSProg.isMeasFree]

/-- Gate count: lowering a single QPL gate produces exactly 1 gate
    in the QuantumSSA program (for unitary gates). -/
theorem lowerGate_gateCount (g : Gate n) (hn : 0 < n) :
    (lowerGate g hn).prog.gateCount = 1 := by
  cases g <;> simp [lowerGate, QSProg.gateCount]

/-! ## Section 6: Pipeline Integration -/

/-- The lowering of a measurement-free program is measurement-free. -/
theorem lowerAux_isMeasFree (hn : 0 < n) (p : QPL n Unit) (hp : p.isMeasFree) :
    ∀ (Γ : QCtx) (env : Fin n → QVar Γ .qubit), (lowerAux hn Γ env p).isMeasFree := by
  induction p with
  | custom e => exact e.elim
  | ret a => intro Γ env; trivial
  | gate g k ih =>
    intro Γ env
    simp only [lowerAux]
    split <;> exact ih hp _ _
  | meas i kt kf => exact absurd hp id
  | fail => exact absurd hp id

/-- The lowering of a measurement-free program is measurement-free. -/
theorem lowerQPL_isMeasFree (hn : 0 < n) (p : QPL n Unit) (hp : p.isMeasFree) :
    (lowerQPL hn p).isMeasFree :=
  lowerAux_isMeasFree hn p hp _ _

/-- Discarding wires emits no gate. -/
theorem discardAll_gateCount {Γ : QCtx} {β : QTy} :
    ∀ {n : ℕ} (env : Fin n → QVar Γ .qubit) (k : QSProg Γ β),
      (discardAll env k).gateCount = k.gateCount
  | 0, _, _ => rfl
  | _ + 1, env, k => by
    simp only [discardAll, QSProg.gateCount]
    exact discardAll_gateCount _ k

/-- The lowering emits at most one gate per gate of the source. -/
theorem lowerAux_gateCount_le (hn : 0 < n) (p : QPL n Unit) :
    ∀ (Γ : QCtx) (env : Fin n → QVar Γ .qubit),
      (lowerAux hn Γ env p).gateCount ≤ p.gateCount := by
  induction p with
  | custom e => exact e.elim
  | ret a => intro Γ env; simp [lowerAux, QSProg.gateCount]
  | gate g k ih =>
    intro Γ env
    simp only [lowerAux]
    split <;> simp only [QSProg.gateCount, XQPL.gateCount] <;> grind
  | meas i kt kf iht ihf =>
    intro Γ env
    have h1 := iht (.qubit :: .bit :: Γ) (envMeas env i)
    have h2 := ihf (.qubit :: .bit :: Γ) (envMeas env i)
    simp only [lowerAux, QSProg.gateCount, XQPL.gateCount]
    omega
  | fail => intro Γ env; simp [lowerAux, discardAll_gateCount, QSProg.gateCount, XQPL.gateCount]

/-- Gate count bound: the lowered program has at most as many gates
    as the original QPL program. -/
theorem lowerQPL_gateCount_le (hn : 0 < n) (p : QPL n Unit) :
    (lowerQPL hn p).gateCount ≤ p.gateCount :=
  lowerAux_gateCount_le hn p _ _

/-! ## Section 7: Examples -/

/-- Example: lower a Hadamard gate on qubit 0 of a 2-qubit system. -/
example : (lowerGate (.H (0 : Fin 2)) (by omega)).prog.gateCount = 1 := by
  simp [lowerGate, QSProg.gateCount]

/-- Example: lower a CNOT gate produces a 2-qubit QuantumSSA operation. -/
example : (lowerGate (.CNOT (0 : Fin 2) (1 : Fin 2)) (by omega)).ty =
    QTy.pair .qubit .qubit := by
  simp [lowerGate]

/-- Example: lowering a Hadamard on qubit 0 of a 1-qubit QPL program. -/
example : (lowerQPL (by omega : 0 < 1) (XQPL.gate (.H 0) (.ret ()))).gateCount = 1 := by
  rfl

/-- Example: lowering Bell-pair preparation (2 gates). -/
example : (lowerQPL (by omega : 0 < 2)
    (XQPL.gate (.H 0) (XQPL.gate (.CNOT 0 1) (.ret ())))).gateCount = 2 := by
  rfl

end CatCrypt.Quantum.QPLToQSSA
