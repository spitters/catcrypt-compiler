/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStages
import CatCrypt.Crypto.SecureCompilation.Haxc.R3ULinkedInstance

/-!
# `linked-stages`: the stages of `compileA` on a module with linked kernels

The root of `lake exe linked-stages`, imported by no module. The first command-line argument
names an entry of `entries`; the program runs `LinkedStages.stagesReport` on the module, layout
and function name of that entry, which prints one line per stage of `compileA` with its time on
standard error. The exit code is `0` when every stage holds and `2` otherwise or when the
argument is missing or unknown.
-/

set_option autoImplicit false

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.Hax (HaxModule)

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStagesMain

/-- The entries: a name, its module, its layout and the function name that `compileA` takes. -/
def entries : List (String × HaxModule × AbiLayout × String) :=
  [("sha256", R3ULinkedInstance.sha256Module, R3ULinkedInstance.sha256EntryAbi, "sha256_entry")]

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStagesMain

open CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStagesMain in
/-- Runs `stagesReport` on the entry named by the first argument. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | name :: _ =>
    match entries.find? (·.1 == name) with
    | some (_, m, σ, fname) =>
      let ok ← LinkedStages.stagesReport m σ fname
      return if ok then 0 else 2
    | none =>
      IO.eprintln s!"usage: linked-stages <entry>; entries: {", ".intercalate (entries.map (·.1))}"
      return 2
  | [] =>
    IO.eprintln s!"usage: linked-stages <entry>; entries: {", ".intercalate (entries.map (·.1))}"
    return 2
