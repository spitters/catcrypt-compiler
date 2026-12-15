/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.ZXStage

/-!
# Entry point of the ZX compiler executable

The entry point `main` of `lake exe catq-zx-compile`: the compile rounds of `catq-compile` with
the ZX stage `Optimization.ZXStage.zxStage` in every round.
-/

@[expose] public section

set_option autoImplicit false

/-- The entry point of `lake exe catq-zx-compile`: `<in.qasm> <out.qasm> [level] [options]`
compiles one file (`Optimization.ZXStage.request`), `--serve` answers request lines on
standard input. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--serve"] => CatCrypt.Quantum.Optimization.ZXStage.serve; pure 0
  | _ =>
    let ans ← CatCrypt.Quantum.Optimization.ZXStage.request args
    IO.println ans
    pure (if ans.startsWith "ok" then 0 else 1)
