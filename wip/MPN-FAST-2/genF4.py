import re, sys, hashlib
S, tag, mod, nm, sym, prefix, pre_n, je, body_a, body_b, jne, post_a, post_b, ret_i, out = sys.argv[1:16]
pre_n, je, body_a, body_b, jne, post_a, post_b, ret_i = map(int, (pre_n, je, body_a, body_b, jne, post_a, post_b, ret_i))
obj = [int(x) for x in open(f'{S}/f/{tag}_obj.txt').read().split(',')]
txt = [int(x) for x in open(f'{S}/f/{tag}_text.txt').read().split(',')]
raw = open(f'{S}/f/{tag}_dec.txt').read()
dec = {}
for e in re.split(r'\n(?=\d+: )', raw):
    k, body = e.split(': ', 1)
    body = ' '.join(body.split())
    for p in ['CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin.JInstr.','CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin.JOperand.']:
        body = body.replace(p, '.')
    body = body.replace('( ', '(').replace(' )', ')')
    dec[int(k)] = body
assert dec[pre_n] == f'JCC 4 {je}', dec[pre_n]
assert dec[jne] == f'JCC 5 {body_a}', dec[jne]
assert dec[ret_i] == 'RET'
def hexlist(bs):
    lines = ['    ' + ', '.join('0x%02x' % b for b in bs[i:i+16]) for i in range(0, len(bs), 16)]
    return '  [ ' + ',\n'.join(lines)[4:] + ' ]'
def seg(a, b):
    return '  [ ' + '\n  , '.join(dec[i] for i in range(a, b+1)) + ' ]'
sha = hashlib.sha256(bytes(obj)).hexdigest()
P = f'MpnAddmulU1Shipped.{prefix}'
o = f'''/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCrypt.Tactic.KernelRfl
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ElfObject
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode

@[expose] public section

set_option autoImplicit false

/-!
# The object of `{sym}` without the `ADC` rewrite, as literals

`MpnFusedUnrollFront.{nm}` is the object the encoder emits for run 1's kernel exported without
`adcOfFused` (`{len(obj)}` bytes, SHA-256 `{sha[:8]}…`). The theorems about the kernel are
stated about these bytes, given here as literals. The prologue and the epilogue are run 1's
(`@@PREN@@`, `@@POSTN@@`); the trip differs from run 1's in the carry-outs of its chains,
`adcx` of two zero words in place of `adc`.

## Main results

* `{prefix}FObj_eq`: the object is the single-leaf ELF object of the encoder's wrapper around
  the function bytes `{prefix}FText`.
* `{prefix}FText_decode`: those bytes decode to `{prefix}FDec`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.{mod}

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr decodeLprog)

/-- The bytes of the object (SHA-256 `{sha}`), as numbers. -/
def {prefix}FObjN : List Nat :=
{hexlist(obj)}

/-- The bytes of the object. -/
def {prefix}FObj : List (BitVec 8) := {prefix}FObjN.map (BitVec.ofNat 8)

/-- The function bytes (the object's `.text`). -/
def {prefix}FTextN : List Nat :=
{hexlist(txt)}

/-- The function bytes. -/
def {prefix}FText : List (BitVec 8) := {prefix}FTextN.map (BitVec.ofNat 8)

/-- **The object is the encoder's ELF wrapping of `{prefix}FText`.** -/
theorem {prefix}FObj_eq :
    {prefix}FObj = ElfObject.buildElfObjectMulti [{{ name := "{sym}", text := {prefix}FText }}] := by
  kernel_rfl

/-- The prologue (indices `0`–`{pre_n - 1}`). -/
def {prefix}FPre : List (JInstr 64) :=
{seg(0, pre_n - 1)}

/-- The trip (indices `{body_a}`–`{body_b}`). -/
def {prefix}FBody : List (JInstr 64) :=
{seg(body_a, body_b)}

/-- The epilogue (indices `{post_a}`–`{post_b}`). -/
def {prefix}FPost : List (JInstr 64) :=
{seg(post_a, post_b)}

/-- The decoded program: the prologue, the zero-trip branch `je {je}`, the trip and its back
    edge `jne {body_a}`, the epilogue and `ret`. -/
def {prefix}FDec : List RInstr :=
  {prefix}FPre.map .op ++ [.jcc 4 {je}] ++ {prefix}FBody.map .op ++ [.jcc 5 {body_a}]
    ++ {prefix}FPost.map .op ++ [.ret]

/-- **The function bytes decode to `{prefix}FDec`.** -/
theorem {prefix}FText_decode : decodeLprog {prefix}FText = some {prefix}FDec := by
  kernel_rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.{mod}
'''
open(out, 'w').write(o)
print(sha[:8], len(obj))
