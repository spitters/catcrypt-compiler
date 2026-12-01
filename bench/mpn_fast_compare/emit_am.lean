/- MPN-FAST-2 bench driver: writes the object of the basecase over the one-limb `addmul_1` position
   (`MpnMulAmFront.amRowsObj`, the bytes of `MpnMulAmShipped.amObj` that
   `mpn_mul_basecase_am_correct` is about) and the run-1 kernels the comparison uses.
   Run from the repository root: `lake env lean bench/mpn_fast_compare/emit_am.lean`. -/
import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmFront
import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront
open CatCrypt.Crypto.SecureCompilation.X86Backend

def wr (dir name : String) (bs? : Option (List (BitVec 8))) : IO Unit := do
  match bs? with
  | some bs =>
      IO.FS.writeBinFile s!"{dir}/{name}.o"
        (ByteArray.mk (bs.map (fun (b : BitVec 8) => b.toNat.toUInt8)).toArray)
      IO.println s!"wrote {name}.o ({bs.length} bytes)"
  | none => IO.println s!"{name}: not encodable"

#eval do
  let d := "bench/mpn_fast_compare/obj"
  IO.FS.createDirAll d
  wr d MpnMulAmFront.amRowsName MpnMulAmFront.amRowsObj
  for u in [1, 2, 4] do
    wr d (MpnAddmulUnrollFront.addmulUName u) (MpnAddmulUnrollFront.addmulUObj u)
