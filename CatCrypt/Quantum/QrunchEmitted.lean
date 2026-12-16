/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrunchExport
public import CatCrypt.Quantum.QrunchRound

/-!
# The statements the basis passes of a round emit

`QrunchExport.Emitted` holds of the statements of `{rx, ry, cx, p}`. The Clifford frame pass
`pauliQ` and the run shortening `shortQ` emit a rotation about the axis a frame conjugates it
to, which can be `rz`, so they keep the wider class `Rot` of one-qubit rotations (`rx`, `ry`,
`rz`, `p`) and `cx`. Every statement of `Rot` has distinct operands in the sense of
`Qelib.Distinct`, and `fuseQ`, `commuteQ`, `pauliQ`, `shortQ` and the basis passes of a round keep
`Rot`; `toQelib` emits `Emitted`, which is `Rot` without `rz`.

## Main results

* `Rot` — the one-qubit rotation statements and `cx`.
* `rot_fuseQ`, `rot_commuteQ`, `rot_pauliQ`, `rot_shortQ` — each pass keeps `Rot`.
* `rot_basisPasses` — the output of the basis passes of a round is in `Rot`.
* `distinct_basisPasses` — its statements have distinct operands.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.OpenQASMImport
open CatCrypt.Quantum.Qelib
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QrunchFuse

namespace CatCrypt.Quantum.QrunchEmitted

variable {n : ℕ}

/-- A one-qubit rotation statement (`rx`, `ry`, `rz`, `p`) or a `cx`. -/
def Rot : QGate n → Prop
  | .rx _ _ | .ry _ _ | .rz _ _ | .p _ _ | .cx _ _ => True
  | _ => False

/-- The statements of `{rx, ry, cx, p}` are in `Rot`. -/
theorem rot_of_emitted {g : QGate n} (h : QrunchExport.Emitted g) : Rot g := by
  cases g <;> simp_all [QrunchExport.Emitted, Rot]

/-- A statement of `Rot` has distinct operands. -/
theorem distinct_of_rot {g : QGate n} (h : Rot g) : Distinct g := by
  cases g <;> simp_all [Rot, Distinct]

/-- A rotation statement is in `Rot`. -/
theorem rot_mkQ (A : Axis) (q : Fin n) (a : PiLin) : Rot (mkQ A q a) := by
  cases A <;> simp [mkQ, Rot]

/-- The statements that emit a pending rotation are in `Rot`. -/
theorem rot_emit (q : Fin n) (e : Pend) : ∀ g ∈ emit q e, Rot g := by
  rcases e with _ | ⟨A, a⟩
  · simp [emit]
  · by_cases h : isId A a = true <;> simp [emit, h, rot_mkQ]

/-- The statements that flush pending rotations are in `Rot`. -/
theorem rot_flushOn (F : Fin n → Pend) (L : List (Fin n)) : ∀ g ∈ flushOn F L, Rot g := by
  intro g hg
  simp only [flushOn, List.mem_flatMap] at hg
  obtain ⟨q, -, hq⟩ := hg
  exact rot_emit q _ g hq

/-- The statements of a list of rotations on one qubit are in `Rot`. -/
theorem rot_onQ (q : Fin n) (l : List (Axis × PiLin)) : ∀ g ∈ onQ q l, Rot g := by
  intro g hg
  simp only [onQ, List.mem_map] at hg
  obtain ⟨e, -, rfl⟩ := hg
  exact rot_mkQ _ _ _

/-- A statement of `Rot` without an axis is a `cx`. -/
theorem cx_of_rot_of_axis_none {g : QGate n} (h : Rot g) (ha : axis? g = none) :
    ∃ c t, g = .cx c t := by
  cases g <;> simp_all [Rot, axis?]

/-- A scan step of `fuseQ` on a statement of `Rot` emits statements of `Rot`. -/
theorem rot_step (v : Vector Pend n) {g : QGate n} (hg : Rot g) :
    ∀ s ∈ (step v g).1, Rot s := by
  intro s hs
  unfold step at hs
  split at hs
  · next q A a h =>
    split at hs
    · next B b hb =>
      split_ifs at hs
      · simp at hs
      · grind [rot_emit]
    · simp at hs
  · next h =>
    obtain ⟨c, t, rfl⟩ := cx_of_rot_of_axis_none hg h
    simp only at hs
    split_ifs at hs
    · simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact rot_flushOn _ _ s hs
      · exact hg
    · simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with (hs | hs) | rfl
      · exact rot_emit _ _ s hs
      · exact rot_emit _ _ s hs
      · exact hg

/-- The scan of `fuseQ` from any state keeps `Rot`. -/
theorem rot_fuseAux (l : List (QGate n)) (hl : ∀ g ∈ l, Rot g) :
    ∀ v : Vector Pend n, ∀ s ∈ fuseAux v l, Rot s := by
  induction l with
  | nil => intro v s hs; exact rot_flushOn _ _ s hs
  | cons g gs ih =>
    intro v s hs
    simp only [fuseAux, List.mem_append] at hs
    rcases hs with hs | hs
    · exact rot_step v (hl g (by simp)) s hs
    · exact ih (fun x hx => hl x (by simp [hx])) _ s hs

/-- `fuseQ` keeps `Rot`. -/
theorem rot_fuseQ (l : List (QGate n)) (hl : ∀ g ∈ l, Rot g) : ∀ s ∈ fuseQ l, Rot s :=
  rot_fuseAux l hl _

/-- `commuteQ` keeps `Rot`. -/
theorem rot_commuteQ (l : List (QGate n)) (hl : ∀ g ∈ l, Rot g) :
    ∀ s ∈ QrunchCommute.commuteQ l, Rot s := by
  intro s hs
  simp only [QrunchCommute.commuteQ, List.mem_reverse] at hs
  exact rot_fuseQ _ (fun g hg => hl g (by simpa using hg)) s hs

/-- A step of the Clifford frame scan on a statement of `Rot` emits statements of `Rot`. -/
theorem rot_frameStep (U W : Vector Pend n) {g : QGate n} (hg : Rot g) :
    ∀ s ∈ (frameStep U W g).1, Rot s := by
  intro s hs
  unfold frameStep at hs
  split at hs
  · next q A a h =>
    simp only [frameRot] at hs
    exact rot_onQ q _ s hs
  · next h =>
    obtain ⟨c, t, rfl⟩ := cx_of_rot_of_axis_none hg h
    simp only at hs
    split_ifs at hs <;> simp only [List.mem_append] at hs
    · rcases hs with hs | hs
      · exact rot_flushOn _ _ s hs
      · exact rot_step U hg s hs
    · rcases hs with (hs | hs) | hs
      · exact rot_emit _ _ s hs
      · exact rot_emit _ _ s hs
      · exact rot_step U hg s hs

/-- The Clifford frame scan from any frames keeps `Rot`. -/
theorem rot_frameAux (l : List (QGate n)) (hl : ∀ g ∈ l, Rot g) :
    ∀ U W : Vector Pend n, ∀ s ∈ (frameAux U W l).1, Rot s := by
  induction l with
  | nil =>
    intro U W s hs
    simp only [frameAux, List.mem_append] at hs
    rcases hs with hs | hs <;> exact rot_flushOn _ _ s hs
  | cons g gs ih =>
    intro U W s hs
    simp only [frameAux, List.mem_append] at hs
    rcases hs with hs | hs
    · exact rot_frameStep U W (hl g (by simp)) s hs
    · exact ih (fun x hx => hl x (by simp [hx])) _ _ s hs

/-- `pauliQ` keeps `Rot`. -/
theorem rot_pauliQ (l : List (QGate n)) (hl : ∀ g ∈ l, Rot g) : ∀ s ∈ (pauliQ l).1, Rot s :=
  rot_frameAux l hl _ _

/-- A step of the run-shortening scan on a statement of `Rot` emits statements of `Rot`. -/
theorem rot_shortStep (U W : Vector Pend n) {g : QGate n} (hg : Rot g) :
    ∀ s ∈ (QrunchShort.shortStep U W g).1, Rot s := by
  intro s hs
  unfold QrunchShort.shortStep at hs
  split at hs
  · next q A a h =>
    exact rot_onQ q _ s hs
  · exact rot_frameStep U W hg s hs

/-- The run-shortening scan from any pending runs keeps `Rot`. -/
theorem rot_shortAux (l : List (QGate n)) (hl : ∀ g ∈ l, Rot g) :
    ∀ U W : Vector Pend n, ∀ s ∈ (QrunchShort.shortAux U W l).1, Rot s := by
  induction l with
  | nil =>
    intro U W s hs
    simp only [QrunchShort.shortAux, List.mem_append] at hs
    rcases hs with hs | hs <;> exact rot_flushOn _ _ s hs
  | cons g gs ih =>
    intro U W s hs
    simp only [QrunchShort.shortAux, List.mem_append] at hs
    rcases hs with hs | hs
    · exact rot_shortStep U W (hl g (by simp)) s hs
    · exact ih (fun x hx => hl x (by simp [hx])) _ _ s hs

/-- `shortQ` keeps `Rot`. -/
theorem rot_shortQ (l : List (QGate n)) (hl : ∀ g ∈ l, Rot g) :
    ∀ s ∈ (QrunchShort.shortQ l).1, Rot s :=
  rot_shortAux l hl _ _

/-- The output statements of the basis passes of a round are in `Rot`. -/
theorem rot_basisPasses (l : List (Gate n)) :
    ∀ s ∈ (QrunchRound.basisPasses l).1, Rot s := by
  unfold QrunchRound.basisPasses
  have h1 := rot_fuseQ _ (fun g hg => rot_of_emitted (QrunchExport.emitted_toQelib l g hg))
  have h2 := rot_commuteQ _ h1
  have h3 := rot_pauliQ _ h2
  have h4 := rot_shortQ _ h3
  exact rot_fuseQ _ h4

/-- The output statements of the basis passes of a round have distinct operands. -/
theorem distinct_basisPasses (l : List (Gate n)) :
    ∀ s ∈ (QrunchRound.basisPasses l).1, Distinct s :=
  fun s hs => distinct_of_rot (rot_basisPasses l s hs)

end CatCrypt.Quantum.QrunchEmitted
