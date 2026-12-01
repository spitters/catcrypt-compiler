/- MPN-FAST-2 bench driver: writes the objects of run 1's kernels exported without `adcOfFused`
   (`MpnFusedUnrollFront`; the u = 1 and u = 2 objects are the ones the `*_u1F_linked_correct` and
   `*_u2F_linked_correct` theorems are about) to bench/mpn_fast_compare/objF.
   Run from the repository root: `lake env lean bench/mpn_fast_compare/emit_fused.lean`. -/
import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnFusedUnrollFront
open CatCrypt.Crypto.SecureCompilation.X86Backend

def wr (dir name : String) (bs? : Option (List (BitVec 8))) : IO Unit := do
  match bs? with
  | some bs =>
      IO.FS.writeBinFile s!"{dir}/{name}.o"
        (ByteArray.mk (bs.map (fun (b : BitVec 8) => b.toNat.toUInt8)).toArray)
      IO.println s!"wrote {name}.o ({bs.length} bytes)"
  | none => IO.println s!"{name}: not encodable"

#eval do
  let d := "bench/mpn_fast_compare/objF"
  IO.FS.createDirAll d
  for u in [1, 2, 4, 8] do
    wr d (MpnAddSubUnrollFront.addUName u) (MpnFusedUnrollFront.addUFObj u)
    wr d (MpnAddSubUnrollFront.subUName u) (MpnFusedUnrollFront.subUFObj u)
    wr d (MpnAddmulUnrollFront.addmulUName u) (MpnFusedUnrollFront.addmulUFObj u)
    wr d (MpnAddmulUnrollFront.submulUName u) (MpnFusedUnrollFront.submulUFObj u)
