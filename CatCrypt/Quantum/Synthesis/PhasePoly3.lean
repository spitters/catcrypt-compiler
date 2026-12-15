/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Synthesis.LocalBall
public import CatCrypt.Quantum.Synthesis.KAKFloat

/-!
# Phase-polynomial candidates for windows of three wires

`ppCand3` is a candidate table for `WinReplace.winStage` at the checker
`IntervalArith.checkLocal 3`. A window on three wires is pulled onto its wires and cut into
runs. In a run every wire carries a one-qubit Clifford frame, tracked from the syntax by the
images of `X` and `Z` (`Frame`); with the initial frames `I`, `H` or `H S H` per wire, the
run is a CNOT network with diagonal rotations and Pauli `X` gates in those frames, whose
linear map, affine bits and exact `PiLin` angle of every parity are collected (`RunSt`). A run
is resynthesized as frames, a shortest CNOT network that realises its linear map and visits
the parities with a non-zero angle (`NetTable`, a breadth-first search over the `168`
linear maps of three bits and the `16` sets of parities of two or three bits, built once per
set of coupled pairs), and frames. The phase of the window is the exact sum of the phases taken
out, plus a multiple of `π/4` read from floating-point matrices.

The table carries no correctness theorem: `IntervalArith.stageBound_winStage_checkLocal` holds
for every candidate table. The candidate is returned only when it lowers the two-qubit gates,
agrees with the window in floating point up to its phase and stays on the window's wires
(`ppCand3With_wires`).

## Main definitions

* `Frame` — a one-qubit Clifford up to a phase, by the images of `X` and `Z`.
* `netTables` — the shortest CNOT networks over each set of coupled pairs.
* `scan`, `synth`, `runsGo` — runs, their resynthesis, and the runs of a window.
* `ppCand3With`, `ppCand3` — the candidate table.

## Main statements

* `ppCand3With_wires` — the gates of a candidate act on the wires of the window.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Synthesis.PhasePoly3

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (mapGate)
open CatCrypt.Quantum.Synthesis.IntervalArith (pullList)
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits)
open CatCrypt.Quantum.Synthesis.KAKFloat (C M2 piF piLinF)

/-! ## Signed Paulis and one-qubit Clifford frames -/

/-- The Pauli operator `i^k X^x Z^z` on one qubit. -/
structure Pauli where
  /-- The power of `i`, modulo `4`. -/
  k : Nat
  /-- The `X` factor. -/
  x : Bool
  /-- The `Z` factor. -/
  z : Bool
  deriving BEq, Inhabited, Repr

namespace Pauli

/-- `X`. -/
def pX : Pauli := ⟨0, true, false⟩

/-- `Z`. -/
def pZ : Pauli := ⟨0, false, true⟩

/-- The product of two Paulis: `Z^z X^x' = (-1)^{z x'} X^x' Z^z`. -/
def mul (p q : Pauli) : Pauli :=
  ⟨(p.k + q.k + if p.z && q.x then 2 else 0) % 4, xor p.x q.x, xor p.z q.z⟩

/-- The axis of a Hermitian Pauli: `some (true, s)` for `±Z`, `some (false, s)` for `±X`,
`s` the sign being `-1`; `none` for `±Y`, the identity and non-Hermitian operators. -/
def axis (p : Pauli) : Option (Bool × Bool) :=
  if p.k % 2 == 1 then none
  else match p.x, p.z with
    | true, false => some (false, p.k % 4 == 2)
    | false, true => some (true, p.k % 4 == 2)
    | _, _ => none

end Pauli

/-- The generators of the frame words: `H`, `S`, `X`, `Z`. -/
inductive Cl where
  | H | S | X | Z
  deriving BEq, Inhabited, Repr

/-- A one-qubit Clifford `F` up to a phase, given by `F† X F` and `F† Z F`. -/
structure Frame where
  /-- `F† X F`. -/
  fx : Pauli
  /-- `F† Z F`. -/
  fz : Pauli
  deriving BEq, Inhabited, Repr

namespace Frame

/-- The identity frame. -/
def one : Frame := ⟨Pauli.pX, Pauli.pZ⟩

/-- `F† P F` for a Pauli `P = i^k X^x Z^z`. -/
def conj (f : Frame) (p : Pauli) : Pauli :=
  let b : Pauli := ⟨p.k % 4, false, false⟩
  let b := if p.x then b.mul f.fx else b
  if p.z then b.mul f.fz else b

/-- `c† X c` and `c† Z c` for a generator `c`. -/
def gen : Cl → Pauli × Pauli
  | .H => (Pauli.pZ, Pauli.pX)
  | .S => (⟨3, true, true⟩, Pauli.pZ)
  | .X => (Pauli.pX, ⟨2, false, true⟩)
  | .Z => (⟨2, true, false⟩, Pauli.pZ)

/-- The frame `c · F`: the generator `c` applied after `F`. -/
def app (f : Frame) (c : Cl) : Frame := ⟨f.conj (gen c).1, f.conj (gen c).2⟩

/-- The frame of a word of generators in circuit order. -/
def ofWord (w : List Cl) : Frame := w.foldl app one

/-- The index of a Pauli among `16` codes. -/
def pcode (p : Pauli) : Nat := (p.k % 4) * 4 + (if p.x then 2 else 0) + (if p.z then 1 else 0)

/-- The index of a frame among `256` codes. -/
def code (f : Frame) : Nat := pcode f.fx * 16 + pcode f.fz

end Frame

/-- Breadth-first search over the frames reached by words of generators: a word for every frame
reached within `fuel` layers, the shortest first. -/
def frameBfs : Nat → Array (Option (List Cl)) → List (Frame × List Cl) → Array (Option (List Cl))
  | 0, t, _ => t
  | fuel + 1, t, frontier =>
    let step := fun (acc : Array (Option (List Cl)) × List (Frame × List Cl))
        (e : Frame × List Cl) (c : Cl) =>
      let f := e.1.app c
      if (acc.1[f.code]!).isSome then acc
      else (acc.1.set! f.code (some (e.2 ++ [c])), (f, e.2 ++ [c]) :: acc.2)
    let r := frontier.foldl (fun acc e => [Cl.H, .S, .X, .Z].foldl (fun a c => step a e c) acc)
      (t, [])
    frameBfs fuel r.1 r.2.reverse

/-- A word of generators for every one-qubit Clifford frame, indexed by `Frame.code`. -/
def frameWords : Array (Option (List Cl)) :=
  frameBfs 8 ((Array.replicate 256 none).set! Frame.one.code (some [])) [(Frame.one, [])]

/-! ## The table of CNOT networks

A state of the search is a linear map of three wires, each wire holding the parity of the
input bits in a mask of three bits, together with the set of the four parities of two or three
bits that the network has visited. -/

/-- The directed pairs `(control, target)` of three wires. -/
def moves : Array (Nat × Nat) := #[(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]

/-- The bit of the undirected pair of a move: `{0,1}` is `1`, `{0,2}` is `2`, `{1,2}` is
`4`. -/
def pairBit (c t : Nat) : Nat :=
  if c + t == 1 then 1 else if c + t == 2 then 2 else 4

/-- The bit of a parity mask of two or three wires in the visited set; `0` for singletons. -/
def visBit : Nat → Nat
  | 3 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 8
  | _ => 0

/-- The mask of wire `q` in the code of a linear map. -/
def getM (code q : Nat) : Nat := (code / 8 ^ q) % 8

/-- The code of a linear map with the mask of wire `q` replaced by `v`. -/
def setM (code q v : Nat) : Nat := code - getM code q * 8 ^ q + v * 8 ^ q

/-- The code of the linear map with masks `m0`, `m1`, `m2`. -/
def mapCode (m0 m1 m2 : Nat) : Nat := m0 + 8 * m1 + 64 * m2

/-- The start of the search: the identity map, nothing visited. -/
def startState : Nat := mapCode 1 2 4 * 16

/-- The state after the move with index `mv`. -/
def nextState (st mv : Nat) : Nat :=
  let code := st / 16
  let (c, t) := moves[mv]!
  let m := getM code t ^^^ getM code c
  setM code t m * 16 + (st % 16 ||| visBit m)

/-- A distance standing for an unreachable state. -/
def unreached : Nat := 1000

/-- The table of a breadth-first search: the distance of each state and its predecessor with
the move to it. -/
structure NetTable where
  /-- The distance of each of the `8192` states. -/
  dist : Array Nat
  /-- The predecessor and the move index of each state. -/
  prev : Array (Nat × Nat)
  deriving Inhabited

/-- The breadth-first search from the queue position `head`, over the moves `allowed`. -/
def bfsGo (allowed : List Nat) : Nat → Array Nat → Nat → NetTable → NetTable
  | 0, _, _, tab => tab
  | fuel + 1, queue, head, tab =>
    if h : head < queue.size then
      let st := queue[head]
      let d := tab.dist[st]!
      let r := allowed.foldl (fun (acc : Array Nat × NetTable) mv =>
        let st' := nextState st mv
        if acc.2.dist[st']! == unreached then
          (acc.1.push st', ⟨acc.2.dist.set! st' (d + 1), acc.2.prev.set! st' (st, mv)⟩)
        else acc) (queue, tab)
      bfsGo allowed fuel r.1 (head + 1) r.2
    else tab

/-- The moves whose undirected pair is in the pair mask `pm`. -/
def allowedMoves (pm : Nat) : List Nat :=
  (List.range 6).filter fun mv => pm &&& pairBit moves[mv]!.1 moves[mv]!.2 != 0

/-- The table of shortest CNOT networks over the pairs of the pair mask `pm`. -/
def netTableOf (pm : Nat) : NetTable :=
  bfsGo (allowedMoves pm) 8200 #[startState] 0
    ⟨(Array.replicate 8192 unreached).set! startState 0, Array.replicate 8192 (0, 0)⟩

/-- The tables of the eight pair masks, built once. -/
def netTables : Array NetTable := (Array.range 8).map netTableOf

/-- The moves from the start to a state, read back from the predecessors. -/
def NetTable.back (tab : NetTable) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | fuel + 1, st, acc =>
    if st == startState then acc
    else
      let (p, mv) := tab.prev[st]!
      tab.back fuel p (moves[mv]! :: acc)

/-- A shortest network from the identity to the linear map `code` that visits every parity of
the set `need` (bits of `visBit`); `none` when the pairs of the table do not reach it. -/
def NetTable.path (tab : NetTable) (code need : Nat) : Option (List (Nat × Nat)) :=
  let best := (List.range 16).foldl (fun (acc : Option (Nat × Nat)) vis =>
    if vis &&& need != need then acc
    else
      let d := tab.dist[code * 16 + vis]!
      if d == unreached then acc
      else match acc with
        | some (d', _) => if d < d' then some (d, vis) else acc
        | none => some (d, vis)) none
  best.map fun (_, vis) => tab.back 32 (code * 16 + vis) []

/-! ## Runs in a frame per wire -/

/-- The state of a wire in a run: `mode` `0` before its first two-qubit gate, `1` in the
network, `2` after a gate the frame does not read; the gates before (`pre`) and after
(`suf`); the frame; the parity mask and the affine bit of its value. -/
structure WireSt where
  /-- `0` untouched, `1` active, `2` frozen. -/
  mode : Nat := 0
  /-- The gates before the first two-qubit gate. -/
  pre : Array (Gate 3) := #[]
  /-- The pending frame. -/
  fr : Frame := Frame.one
  /-- The parity mask of the wire's value. -/
  par : Nat := 0
  /-- The affine bit of the wire's value. -/
  aff : Bool := false
  /-- The gates after the wire is frozen. -/
  suf : Array (Gate 3) := #[]
  deriving Inhabited

/-- The state of a run: the wires, the angle of every parity mask, the phase taken out (the
run is `e^{i·phase}` times its resynthesis) and the number of two-qubit gates read. -/
structure RunSt where
  /-- The three wires. -/
  ws : Array WireSt
  /-- The angle of each parity mask `0..7`. -/
  terms : Array PiLin
  /-- The phase taken out. -/
  phase : PiLin
  /-- The two-qubit gates read. -/
  cx : Nat

/-- The state at the start of a run. -/
def RunSt.init : RunSt :=
  ⟨#[{ par := 1 }, { par := 2 }, { par := 4 }], Array.replicate 8 0, 0, 0⟩

/-- The initial frame word of choice `g`: the identity, `H`, `H S H`. -/
def gWord : Nat → List Cl
  | 1 => [.H]
  | 2 => [.H, .S, .H]
  | _ => []

/-- The inverse of the word `gWord g`. -/
def gInvWord : Nat → List Cl
  | 1 => [.H]
  | 2 => [.H, .S, .S, .S, .H]
  | _ => []

/-- The frame choice of wire `q` in the combination `combo` (`0..26`). -/
def choice (combo q : Nat) : Nat := (combo / 3 ^ q) % 3

namespace RunSt

/-- The factor `e^{iθ v}` for the value `v = parity(m) ⊕ a`. -/
def addVal (s : RunSt) (m : Nat) (a : Bool) (θ : PiLin) : RunSt :=
  if a then { s with phase := s.phase + θ, terms := s.terms.modify m (· - θ) }
  else { s with terms := s.terms.modify m (· + θ) }

/-- Apply `f` to wire `q`. -/
def modW (s : RunSt) (q : Nat) (f : WireSt → WireSt) : RunSt := { s with ws := s.ws.modify q f }

/-- Wire `q` enters the network with the frame of choice `g`. -/
def activate (s : RunSt) (g q : Nat) : RunSt :=
  if s.ws[q]!.mode == 0 then s.modW q fun w => { w with mode := 1, fr := Frame.ofWord (gInvWord g) }
  else s

/-- A Pauli `Z` (`isZ`) or `X` on wire `q` of the network. -/
def pauli (s : RunSt) (q : Nat) (isZ : Bool) : RunSt :=
  let w := s.ws[q]!
  if isZ then s.addVal w.par w.aff 1 else s.modW q fun w => { w with aff := !w.aff }

/-- A CNOT of the network. -/
def cnot (s : RunSt) (c t : Nat) : RunSt :=
  let wc := s.ws[c]!
  s.modW t fun w => { w with par := w.par ^^^ wc.par, aff := xor w.aff wc.aff }

/-- A CZ of the network: `π x y = π/2 x + π/2 y - π/2 (x ⊕ y)`. -/
def cz (s : RunSt) (a b : Nat) : RunSt :=
  let wa := s.ws[a]!
  let wb := s.ws[b]!
  let h : PiLin := ⟨0, 1 / 2⟩
  ((s.addVal wa.par wa.aff h).addVal wb.par wb.aff h).addVal (wa.par ^^^ wb.par)
    (xor wa.aff wb.aff) (-h)

end RunSt

/-- The angle of a diagonal gate: `T`, `T†`, `S`, `Z` and `RzQ`. -/
def rotAngle? : Gate 3 → Option PiLin
  | .T _ => some ⟨0, 1 / 4⟩
  | .Tdg _ => some ⟨0, -(1 / 4)⟩
  | .S _ => some ⟨0, 1 / 2⟩
  | .Z _ => some 1
  | .RzQ _ t => some t
  | _ => none

/-- A frame word of a Clifford gate up to a phase; `none` for a gate that is not one. -/
def cliffWord? : Gate 3 → Option (List Cl)
  | .H _ => some [.H]
  | .X _ => some [.X]
  | .Y _ => some [.Z, .X]
  | .S _ => some [.S]
  | .Z _ => some [.Z]
  | .RzQ _ t =>
    if t.a == 0 && (2 * t.b).den == 1 then some (List.replicate ((2 * t.b).num % 4).toNat .S)
    else none
  | _ => none

/-- The wire of a one-qubit gate. -/
def oneWire (g : Gate 3) : Nat := ((targetQubits g).headD 0).val

/-- A one-qubit gate on wire `q` of the run. -/
def RunSt.step1 (s : RunSt) (q : Nat) (g : Gate 3) : RunSt :=
  let w := s.ws[q]!
  match w.mode with
  | 0 => s.modW q fun w => { w with pre := w.pre.push g }
  | 1 =>
    let rot := match rotAngle? g, w.fr.fz.axis with
      | some θ, some (true, neg) => some (s.addVal w.par (xor w.aff neg) θ)
      | _, _ => none
    match rot with
    | some s' => s'
    | none =>
      match cliffWord? g with
      | some cw => s.modW q fun w => { w with fr := cw.foldl Frame.app w.fr }
      | none => s.modW q fun w => { w with mode := 2, suf := #[g] }
  | _ => s.modW q fun w => { w with suf := w.suf.push g }

/-- A controlled Pauli `(I + Z_a + P_b - Z_a P_b) / 2` on the wires `a`, `b` of the run,
`P_b` being `X` (`isX`, a CNOT) or `Z` (a CZ); `none` when a wire is frozen or the frames do not
turn it into a CNOT or a CZ of the network. -/
def RunSt.step2 (s : RunSt) (combo a b : Nat) (isX : Bool) : Option RunSt := do
  if s.ws[a]!.mode == 2 || s.ws[b]!.mode == 2 then none
  let s := (s.activate (choice combo a) a).activate (choice combo b) b
  let (za, na) ← (s.ws[a]!.fr.conj Pauli.pZ).axis
  let (zb, nb) ← (s.ws[b]!.fr.conj (if isX then Pauli.pX else Pauli.pZ)).axis
  let s := if nb then s.pauli a za else s
  let s := if na then s.pauli b zb else s
  let s := if na && nb then { s with phase := s.phase + 1 } else s
  let s := { s with cx := s.cx + 1 }
  match za, zb with
  | true, false => some (s.cnot a b)
  | false, true => some (s.cnot b a)
  | true, true => some (s.cz a b)
  | false, false => none

/-- The longest run from the start of `gs` at the frame choices `combo`: the state and the
number of gates read. -/
def scan (combo : Nat) : RunSt → Nat → List (Gate 3) → RunSt × Nat
  | s, k, [] => (s, k)
  | s, k, g :: gs =>
    match g with
    | .CNOT c t =>
      match s.step2 combo c.val t.val true with
      | some s' => scan combo s' (k + 1) gs
      | none => (s, k)
    | .CZ a b =>
      match s.step2 combo a.val b.val false with
      | some s' => scan combo s' (k + 1) gs
      | none => (s, k)
    | .Rz _ _ => (s, k)
    | _ => scan combo (s.step1 (oneWire g) g) (k + 1) gs

/-! ## Emission -/

/-- Wire `q` of three. -/
def fin3 (q : Nat) : Fin 3 := ⟨q % 3, Nat.mod_lt _ (by decide)⟩

/-- The gates of a frame word on wire `q`. -/
def clGates (q : Nat) (w : List Cl) : List (Gate 3) :=
  w.map fun
    | .H => .H (fin3 q)
    | .S => .S (fin3 q)
    | .X => .X (fin3 q)
    | .Z => .Z (fin3 q)

/-- The two-qubit gates of a gate list. -/
def cx2 {m : ℕ} (l : List (Gate m)) : Nat :=
  l.countP fun | .CNOT _ _ => true | .CZ _ _ => true | _ => false

/-- The resynthesis of a run: the gates before, the initial frames, the network with each
parity's rotation at its first visit, the affine bits, the final frames and the gates after;
`none` when the table has no network or a frame has no word. -/
def synth (tab : NetTable) (combo : Nat) (s : RunSt) : Option (List (Gate 3)) := do
  let w := fun (q : Nat) => s.ws[q]!
  let qs := [0, 1, 2]
  let code := mapCode (w 0).par (w 1).par (w 2).par
  let live := fun m => !((s.terms.getD m 0)).isTrivial
  let need := (List.range 8).foldl (fun acc m => if live m then acc ||| visBit m else acc) 0
  let path ← tab.path code need
  let pre := qs.flatMap fun q => (w q).pre.toList
  let gs := qs.flatMap fun q => if (w q).mode == 0 then [] else clGates q (gWord (choice combo q))
  let sing := qs.flatMap fun q =>
    if live (2 ^ q) then [Gate.RzQ (fin3 q) (s.terms.getD (2 ^ q) 0)] else []
  let net := path.foldl (fun (acc : List (Gate 3) × Array Nat × Nat) (c, t) =>
    let ms := acc.2.1
    let m := ms[t]! ^^^ ms[c]!
    let ms := ms.set! t m
    let acc1 := acc.1 ++ [Gate.CNOT (fin3 c) (fin3 t)]
    if visBit m != 0 && live m && acc.2.2 &&& visBit m == 0 then
      (acc1 ++ [Gate.RzQ (fin3 t) (s.terms.getD m 0)], ms, acc.2.2 ||| visBit m)
    else (acc1, ms, acc.2.2)) ([], #[1, 2, 4], 0)
  let xs := qs.flatMap fun q => if (w q).aff then [Gate.X (fin3 q)] else []
  let fs ← qs.foldlM (fun (acc : List (Gate 3)) q =>
    if (w q).mode == 0 then some acc
    else do
      let word ← frameWords[(w q).fr.code]!
      pure (acc ++ clGates q word)) []
  let suf := qs.flatMap fun q => (w q).suf.toList
  pure (pre ++ gs ++ sing ++ net.1 ++ xs ++ fs ++ suf)

/-- The best run at the start of `gs` over the `27` frame choices: the longest, then the one
with the fewest two-qubit gates after resynthesis. Its gates read, the resynthesis and the
phase taken out. -/
def bestRun (tab : NetTable) (gs : List (Gate 3)) : Nat × Option (List (Gate 3) × PiLin) :=
  (List.range 27).foldl (fun (acc : Nat × Option (List (Gate 3) × PiLin)) combo =>
    let (s, k) := scan combo RunSt.init 0 gs
    let r := (synth tab combo s).map fun l => (l, s.phase)
    let cost := fun (o : Option (List (Gate 3) × PiLin)) => (o.map fun p => cx2 p.1).getD 1000
    if k > acc.1 || (k == acc.1 && cost r < cost acc.2) then (k, r) else acc) (0, none)

/-- The runs of `gs` one after another, each resynthesized when that lowers its two-qubit
gates: the gates and the sum of the phases taken out. -/
def runsGo (tab : NetTable) : Nat → List (Gate 3) → List (Gate 3) × PiLin
  | 0, gs => (gs, 0)
  | _ + 1, [] => ([], 0)
  | fuel + 1, g :: gs =>
    let (k, r) := bestRun tab (g :: gs)
    let k := max k 1
    let orig := (g :: gs).take k
    let (out, φ) := match r with
      | some (l, φ) => if cx2 l < cx2 orig then (l, φ) else (orig, 0)
      | none => (orig, 0)
    let rest := runsGo tab fuel ((g :: gs).drop k)
    (out ++ rest.1, φ + rest.2)

/-! ## The phase, fixed numerically -/

/-- The `2 × 2` matrix of a one-qubit gate; the identity for other gates. -/
def m2 : Gate 3 → M2
  | .H _ => M2.had
  | .X _ => ⟨C.zero, C.one, C.one, C.zero⟩
  | .Y _ => ⟨C.zero, ⟨0, -1⟩, ⟨0, 1⟩, C.zero⟩
  | .Z _ => M2.rz piF
  | .S _ => M2.rz (piF / 2)
  | .T _ => M2.rz (piF / 4)
  | .Tdg _ => M2.rz (-(piF / 4))
  | .RzQ _ t => M2.rz (piLinF t)
  | _ => M2.id

/-- A gate applied to a state vector of three qubits, qubit `q` the bit `q` of the index. -/
def applyF (v : Array C) (g : Gate 3) : Array C :=
  match g with
  | .CNOT c t =>
    (Array.range 8).map fun i => v[if i.testBit c.val then i ^^^ 2 ^ t.val else i]!
  | .CZ a b =>
    (Array.range 8).map fun i => if i.testBit a.val && i.testBit b.val then -v[i]! else v[i]!
  | .Rz _ _ => v
  | _ =>
    let q := oneWire g
    let A := m2 g
    (Array.range 8).map fun i =>
      let lo := i &&& (7 - 2 ^ q)
      let hi := lo ||| 2 ^ q
      if i.testBit q then A.a10 * v[lo]! + A.a11 * v[hi]! else A.a00 * v[lo]! + A.a01 * v[hi]!

/-- `tr(A† B)` for the matrices `A`, `B` of two gate lists on three qubits. -/
def innerF (gs rs : List (Gate 3)) : C :=
  (List.range 8).foldl (fun acc j =>
    let e := (Array.replicate 8 C.zero).set! j C.one
    let a := gs.foldl applyF e
    let b := rs.foldl applyF e
    (List.range 8).foldl (fun acc i => acc + a[i]!.conj * b[i]!) acc) C.zero

/-- The nearest integer of a float. -/
def roundInt (x : Float) : Int :=
  let r := Float.round x
  if r < 0 then -((-r).toUInt64.toNat : Int) else (r.toUInt64.toNat : Int)

/-- The phase `φ` with `rs ≈ e^{iφ} gs`: `-φt` plus the multiple of `π/4` that the inner
product of the floating-point matrices gives; `none` when the matrices are not equal up to a
phase within `10⁻⁹` or the residual is not a multiple of `π/4`. -/
def phaseFix (gs rs : List (Gate 3)) (φt : PiLin) : Option PiLin :=
  let z := innerF gs rs
  if 8 - z.abs > 1e-9 then none
  else
    let r := z.arg - piLinF (-φt)
    let k := roundInt (r / (piF / 4))
    let d := r - Float.ofInt k * (piF / 4)
    if d.abs > 1e-6 then none else some (-φt + ⟨0, (k : ℚ) / 4⟩)

/-! ## The candidate -/

/-- The pair mask of the two-qubit gates of a list on three wires. -/
def pairMask (l : List (Gate 3)) : Nat :=
  l.foldl (fun acc g => match g with
    | .CNOT a b | .CZ a b => if a == b then acc else acc ||| pairBit a.val b.val
    | _ => acc) 0

/-- The resynthesis of a window on exactly three wires: the window pulled onto its wires, cut
into runs, each run whose resynthesis has fewer two-qubit gates replaced by it, with the phase;
`none` when the two-qubit gates do not fall or the matrices do not agree in floating point.
With `pairsOnly` the networks use only the pairs of wires the window couples. -/
def ppCore (pairsOnly : Bool) {n : ℕ} (blk : List (Gate n)) :
    Option (List (Gate n) × PiLin) := do
  let ws := (blk.flatMap targetQubits).dedup
  if ws.length != 3 then none
  let w0 ← ws.head?
  let q : Fin 3 → Fin n := fun i => ws.getD i.val w0
  let b3 ← pullList q blk
  if b3.any fun | .Rz _ _ => true | _ => false then none
  let tab := netTables[if pairsOnly then pairMask b3 else 7]!
  let (r3, φt) := runsGo tab (b3.length + 1) b3
  if cx2 r3 ≥ cx2 b3 then none
  let φ ← phaseFix b3 r3 φt
  pure (r3.map (mapGate q), φ)

/-- A candidate kept only when its gates act on the wires `ws`. -/
def wireGuard {n : ℕ} (ws : List (Fin n)) (p : List (Gate n) × PiLin) :
    Option (List (Gate n) × PiLin) :=
  if p.1.all (fun g => (targetQubits g).all (· ∈ ws)) then some p else none

/-- **The three-wire phase-polynomial candidate**: `ppCore`, kept when every gate stays on the
window's wires. -/
def ppCand3With (pairsOnly : Bool) {n : ℕ} (blk : List (Gate n)) :
    Option (List (Gate n) × PiLin) :=
  (ppCore pairsOnly blk).bind (wireGuard (blk.flatMap targetQubits).dedup)

/-- The candidate over all pairs of the three wires. -/
def ppCand3 {n : ℕ} (blk : List (Gate n)) : Option (List (Gate n) × PiLin) :=
  ppCand3With false blk

/-- The gates of a candidate act on the wires of the window. -/
theorem ppCand3With_wires (pairsOnly : Bool) {n : ℕ} {blk rs : List (Gate n)} {φ : PiLin}
    (h : ppCand3With pairsOnly blk = some (rs, φ)) :
    ∀ g ∈ rs, ∀ q ∈ targetQubits g, q ∈ (blk.flatMap targetQubits).dedup := by
  simp only [ppCand3With, Option.bind_eq_some_iff] at h
  obtain ⟨p, -, hp⟩ := h
  unfold wireGuard at hp
  split at hp
  · grind
  · simp at hp

end CatCrypt.Quantum.Synthesis.PhasePoly3
