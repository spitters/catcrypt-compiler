/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Benchmark.QrunchCompile
public import CatCrypt.Quantum.Optimization.RouteCheck

/-!
# Entry point of the compiler executable

The entry point `main` of `lake exe catq-compile`. It lives apart from `QrunchCompile` so that
a module importing `QrunchCompile` can declare its own `main` for another executable.
-/

@[expose] public section

set_option autoImplicit false

/-- The entry point of `lake exe catq-compile`: `<in.qasm> <out.qasm> [level]`
compiles one file (with `--win-table <file>` and `--dump-windows <file>` of `WinTable`),
`--route <schedule>` compiles the routed output of an external router
after `RouteCheck.routeChecked` accepts it, `--serve` answers request lines of both kinds on
standard input (`QrunchCompile.serve` at `RouteCheck.requestRoute`). -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--serve"] =>
    CatCrypt.Quantum.Benchmark.QrunchCompile.serve
      CatCrypt.Quantum.Optimization.RouteCheck.requestRoute
    pure 0
  | _ =>
    let ans ← CatCrypt.Quantum.Optimization.RouteCheck.requestRoute args
    IO.println ans
    pure (if ans.startsWith "ok" then 0 else 1)
