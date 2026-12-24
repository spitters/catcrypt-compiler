import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnRuntimeBytesEmit
import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped

/-! Writes the verified-encoder objects of `mpn_shift_rt`, `mpn_cmp_ct` and
`mpn_mul_basecase_am` into this crate's `obj/`. The object of the product is the literal
`MpnMulAmShipped.amObj`, the one `mpn_mul_basecase_am_linked_correct` is about. Run from the
dev root, the working directory of every build of the workspace:
`lake env lean --run ../catcrypt-compiler/crates/catcrypt-mpn/emit_rt_objs.lean`. -/

open CatCrypt.Crypto.SecureCompilation.X86Backend in
def main : IO Unit := do
  let dir : System.FilePath := "../catcrypt-compiler/crates/catcrypt-mpn/obj"
  for (name, p) in MpnRuntimeBytesEmit.kernels do
    unless name.startsWith "mpn_mul_basecase" do
      match MpnRuntimeBytesEmit.objBytes p with
      | some bs => IO.FS.writeBinFile (dir / s!"{name}.o") (MpnRuntimeBytesEmit.toByteArray bs)
      | none => throw (IO.userError s!"{name}: outside the byte encoder")
  IO.FS.writeBinFile (dir / "mpn_mul_basecase_am_owned.o")
    (MpnRuntimeBytesEmit.toByteArray MpnMulAmShipped.amObj)
