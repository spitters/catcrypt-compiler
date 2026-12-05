/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Programs.QrispPrograms

/-!
# The export executable for the programs of the Qrisp-like environments

`lake exe qrisp-export [dir]` writes the OpenQASM 2 export (`QrunchExport.exportQASM`) of the
gate lists of the programs of `Programs.QrispPrograms` to `<dir>/<name>.qasm`, over
`{rx, ry, cx, p}` with exact angles (default directory `bench/qasm/qrisp-programs`, relative to
the compiler package), and prints one line `<name> <phase>` per file with the
exact global phase `QrunchExport.exportPhase` (`XQPL.qelibListMatrix_export_xqpl`):

* `qrisp_cdraper` — `controlledDraper`, 7 qubits;
* `qrisp_grover_oracle` — `groverOracle`, 6 qubits;
* `qrisp_grover_oracle_ladder` — `groverOracleLadder`, 8 qubits;
* `qrisp_qpe_t` — `qpeT`, 4 qubits.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Benchmark.QrispProgramsExport

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.QPL CatCrypt.Quantum.QrunchExport
open CatCrypt.Quantum.Programs.QrispPrograms

attribute [local irreducible] CatCrypt.Quantum.QRegister.Reg.withEq in
attribute [local irreducible] CatCrypt.Quantum.QPL.XQPL.withEqLadder in
/-- The exported programs: a name and the text and phase of the export, `none` for a list
    with the real-angle `Rz`. -/
def programs : List (String × Option (String × PiLin)) :=
  [("qrisp_cdraper",
      exportChecked (controlledDraper.toGates (XQPL.isMeasFree_ofGates _))),
   ("qrisp_grover_oracle", exportChecked (groverOracle.toGates groverOracle_measFree)),
   ("qrisp_grover_oracle_ladder",
      exportChecked (groverOracleLadder.toGates groverOracleLadder_measFree)),
   ("qrisp_qpe_t", exportChecked (qpeT.toGates qpeT_measFree))]

/-- Write each program to `<dir>/<name>.qasm` and print its phase. -/
def run (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut rc : UInt32 := 0
  for (name, r) in programs do
    match r with
    | some (text, ph) =>
      IO.FS.writeFile (dir / s!"{name}.qasm") text
      IO.println s!"{name} {ph.toQASM}"
    | none =>
      IO.println s!"{name} error: the list has a real-angle Rz"
      rc := 1
  pure rc

end CatCrypt.Quantum.Benchmark.QrispProgramsExport

/-- The entry point of `lake exe qrisp-export <dir>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | [] => CatCrypt.Quantum.Benchmark.QrispProgramsExport.run "bench/qasm/qrisp-programs"
  | [d] => CatCrypt.Quantum.Benchmark.QrispProgramsExport.run d
  | _ => do
    IO.eprintln "usage: qrisp-export [dir]"
    pure 2
