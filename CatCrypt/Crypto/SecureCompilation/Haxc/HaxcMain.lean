/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.HaxcCli

set_option autoImplicit false
set_option compiler.extract_closed false

/-!
# `haxc`: the hax compiler on a hax frontend export

The root of `lake exe haxc`, imported by no module. The program is the command line
`HaxcCli.run` (`Haxc/HaxcCli.lean`) at the table without kernels, `LinkTable.Table.empty`:

```
haxc <hax_frontend_export.json> [--fn NAME] [--name CRATE] [--link FN]...
```

It reads a hax frontend export at run time and runs `compileA` on the module of one function
of the crate. Every name given by `--link` is refused (`LinkTable.LinkError.noKernel`, exit
`2`), since the table has no kernel. The executable `haxc-linked` (`Haxc/HaxcLinkedMain.lean`)
runs the same command line at the table of the proved hash and symmetric kernels. The table
is in a separate root because the modules of these kernels compute their checks and frames
when an executable that imports them starts.

## The theorem of the output

An output `(P, bytes)` of `haxc` is an output of `HaxcCli.compileLinked` at the empty table.
`HaxcCli.compileLinked_correct` gives for it the conclusion of
`LinkTable.haxc_correct_table` on every run of the module `linkReached ls m`, where `m` is the
module `crateModuleR` of the function and `ls` the selection; at the empty table the
selection is empty (`LinkTable.select_empty`), so the module is `m`.
-/

open CatCrypt.Crypto.SecureCompilation.Haxc in
/-- The command line `HaxcCli.run` at the table without kernels. -/
def main (args : List String) : IO UInt32 :=
  HaxcCli.run "haxc" LinkTable.Table.empty args
