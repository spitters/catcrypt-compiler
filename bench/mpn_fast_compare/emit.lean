/- Front-kernel bench driver: writes the objects of the front-generated kernels for the C harnesses.
   Run from the repository root: `lake env lean bench/mpn_fast_compare/emit.lean`
   (writes bench/mpn_fast_compare/obj/*.o). The u = 2 objects are the ones the linked theorems
   `mpn_add_n_u2_linked_correct`, `mpn_sub_n_u2_linked_correct` and
   `mpn_addmul_1_u2_linked_correct` are about; the other unroll factors come from the same
   generators without a linked theorem. -/
import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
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
  for u in [1, 2, 4] do
    wr d (MpnAddSubUnrollFront.addUName u) (MpnAddSubUnrollFront.addUObj u)
    wr d (MpnAddSubUnrollFront.subUName u) (MpnAddSubUnrollFront.subUObj u)
    wr d (MpnAddmulUnrollFront.addmulUName u) (MpnAddmulUnrollFront.addmulUObj u)
    wr d (MpnAddmulUnrollFront.submulUName u) (MpnAddmulUnrollFront.submulUObj u)
