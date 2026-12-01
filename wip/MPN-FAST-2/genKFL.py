import re, sys, json
S, cfgname = sys.argv[1], sys.argv[2]
X = '/home/user/catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/X86Backend/'
C = json.load(open(f'{S}/gen/{cfgname}.json'))
L = open(X + C['lc'] + '.lean').read()
opens = L[L.index('\nopen ') + 1: L.index('\n', L.index('LprogBytesDecode (decodeLprog)'))]
# the run-1 bytes theorem proof and linked statement
bstart = L.index('theorem ' + C['bytes_thm'])
bproof = L[L.index(':= by\n', bstart) + len(':= by\n'): L.index('\n/--', bstart)]
lstart = L.index('theorem ' + C['linked_thm'])
lstmt = L[lstart: L.index(':= by\n', lstart)]
lines = [l.split('|', 1)[1] for l in open(f'{S}/f/{C["tag"]}_fused.txt').read().strip().split('\n')]
lit = ',\n'.join('      ' + l for l in lines)
run1 = open(X + 'MpnAddmulU1ExportTerm.lean').read().split('\n')
imps = [l for l in run1[:40] if l.startswith('import all')]
P = C['p']   # e.g. smU1
def ren(t):
    t = re.sub(r'\b' + P + r'Obj_eq\b', P + 'FObj_eq', t)
    t = re.sub(r'\b' + P + r'Text_decode\b', P + 'FText_decode', t)
    t = re.sub(r'\b' + P + r'Obj\b', P + 'FObj', t)
    t = re.sub(r'\b' + P + r'Text\b', P + 'FText', t)
    t = re.sub(r'\b' + P + r'Dec\b', P + 'FDec', t)
    t = re.sub(r'\b' + C['halts'] + r'\b', C['halts'].replace('_', 'F_', 1), t)
    return t
lstmtF = ren(lstmt).replace('theorem ' + C['linked_thm'], 'theorem ' + C['linked_thmF'])
lstmtF = lstmtF.replace(C['front_obj_run1'], C['front_obj_F'])
bproofF = ren(bproof)
mulhi = C['mulhi']
expo = (f'''(AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc {C['com']} ({C['name']} {C.get('u', 1)}) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))''' if mulhi else
        f'''(AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc {C['com']} ({C['name']} {C.get('u', 1)}) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]))''')
fusedExpr = f'AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody {C["physLit"]} true)' if mulhi else f'AdxChainFuse.fuseAdxChainBody {C["physLit"]}'
simps = ('AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,\n      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,'
         if mulhi else 'AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,\n      ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,')
mod = C['mod']
o = f'''/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

''' + '\n'.join(imps) + f'''
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnFusedUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.{C['bvF']}
public import CatCrypt.Crypto.SecureCompilation.X86Backend.{C['lc']}

@[expose] public section

set_option autoImplicit false

/-!
# {C['title']} without the `ADC` rewrite: the front's object

`MpnFusedUnrollFront.{C['front_obj_name']} {C.get('u', 1)}` exports run 1's front program without `adcOfFused`.
Up to the fusions the export is run 1's (`{C['et']}.{C['physAbi_eq']}`); the fused body, its
encodability and its bytes are evaluated by the kernel, so the object is
`{C['shippedF']}.{P}FObj` (`{P}FObjBytes_eq`). With `{C['bvF']}.{C['halts'].replace('_', 'F_', 1)}` and
run 1's layout this gives the linked theorem in the form of `{C['lc']}.{C['linked_thm']}`.

## Main results

* `{P}FObjBytes_eq`: `MpnFusedUnrollFront.{C['front_obj_name']} {C.get('u', 1)} = some {P}FObj`.
* `{C['linked_thmF']}`: the linked theorem, for every limb count.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.{mod}

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
{opens}
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['lc']}
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['shippedF']}
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['bvF']} ({C['halts'].replace('_', 'F_', 1)})
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['frontmod']} ({C['name']})
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['et']}
  ({C['com']} {C['prog_one']} {C['physLit']} {C['physAbi_eq']})
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The fused chains and the bytes -/

/-- The physical body after the chain fusion. -/
def {P}FFusedLit : Lcmd := ([
{lit} ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem {P}FFused_eq : {fusedExpr} = {P}FFusedLit := by
  kernel_rfl

theorem {P}FFusedLit_encodable : encodableLcmd {P}FFusedLit = true := by kernel_rfl

theorem {P}FFusedLit_bytes : encodeLfundefBytes {P}FFusedLit = {P}FText := by
  kernel_rfl

/-- **The object bytes without the `ADC` rewrite are the literal object.** -/
theorem {P}FObjBytes_eq : MpnFusedUnrollFront.{C['front_obj_name']} {C.get('u', 1)} = some {P}FObj := by
  have hl : MpnFusedUnrollFront.{C['lprogF']} {C.get('u', 1)} = some {expo} := by
    rw [MpnFusedUnrollFront.{C['lprogF']}, MpnFusedUnrollFront.{C['exportF']}, {C['prog_one']}]; rfl
  have hb : {expo}.lp_funcs
      = [({C['name']} {C.get('u', 1)}, {{ (ComL.toLfundefPhysAbiScalarAcc {C['com']} (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := {P}FFusedLit }})] := by
    simp only [{simps}
      {C['physAbi_eq']}, {P}FFused_eq]
  rw [MpnFusedUnrollFront.{C['front_obj_name']}, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, {P}FFusedLit_encodable])]
  rw [{P}FObj_eq, ← {P}FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 2. The linked theorem -/

/-- **{C['title']} without the `ADC` rewrite, from the object list**, in the form of
    `{C['lc']}.{C['linked_thm']}`, about the object of `MpnFusedUnrollFront.{C['lprogF']} {C.get('u', 1)}`. -/
{lstmtF}:= by
  refine ⟨{P}FObjBytes_eq, {P}FObj_eq, {P}FText_decode, ?_⟩
  intro s0 {C.get('cnt', 'n')} {C['intro_rest']}
{C['proof_fix'](bproofF) if False else ''}'''
# adapt the bytes proof: it starts with `refine ⟨..._eq, ..._decode, ?_⟩\n  intro s0 n hrdx hS\n`
bp = bproofF.split('\n')
bp = [l for l in bp if not l.strip().startswith('refine ⟨' + P + 'FObj_eq') and not l.strip().startswith('intro s0 ')]
bp = '\n'.join(bp)
bp = bp.replace(C['halts_call_old'], C['halts_call_new'])
o += bp.rstrip() + '\n\nend CatCrypt.Crypto.SecureCompilation.X86Backend.' + mod + '\n'
open(X + mod + '.lean', 'w').write(o)
print('wrote', mod)
