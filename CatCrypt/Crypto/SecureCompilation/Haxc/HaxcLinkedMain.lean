/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.HaxcCli
import CatCrypt.Crypto.SecureCompilation.Haxc.KernelTable

set_option autoImplicit false
set_option compiler.extract_closed false

/-!
# `haxc-linked`: the hax compiler with the table of proved kernels

The root of `lake exe haxc-linked`, imported by no module. The program is the command line
`HaxcCli.run` (`Haxc/HaxcCli.lean`) at the table `KernelTable.kernelTable` of the proved hash
and symmetric kernels (`Haxc/KernelTable.lean`):

```
haxc-linked <hax_frontend_export.json> [--fn NAME] [--name CRATE] [--link FN]...
```

Each function named by `--link` is selected in the table by `LinkTable.select`; a refusal of
the selection is printed and the program exits `2`. Otherwise `compileA` runs on the module of
the function with the selected kernels it reaches linked. The printed assembly holds the code
of the function, not that of the kernels it calls. The modules of the kernels compute their
checks and frames when the executable starts; the executable `haxc` (`Haxc/HaxcMain.lean`)
has the same command line at the empty table and does not import them.

## The theorem of the output

An output `(P, bytes)` is an output of `HaxcCli.compileLinked` at `kernelTable`, and
`HaxcCli.compileLinked_correct` gives for it the conclusion of `LinkTable.haxc_correct_table`
on every run of the linked module `linkReached ls m`. The theorem
`LinkTable.haxc_correct_table_source` gives the same conclusion from a run of the module `m`
before linking, under the relation `LinkStepsTyped.LinkAgrees` between each replaced function
and its kernel.
-/

open CatCrypt.Crypto.SecureCompilation.Haxc in
/-- The command line `HaxcCli.run` at the table of the proved hash and symmetric kernels. -/
def main (args : List String) : IO UInt32 :=
  HaxcCli.run "haxc-linked" KernelTable.kernelTable args
