import re, sys, hashlib
S = sys.argv[1]
obj = [int(x) for x in open(f'{S}/am_obj.txt').read().split(',')]
txt = [int(x) for x in open(f'{S}/am_text.txt').read().split(',')]
raw = open(f'{S}/am_dec.txt').read()
ents = re.split(r'\n(?=\d+: )', raw)
dec = {}
for e in ents:
    k, body = e.split(': ', 1)
    body = ' '.join(l.strip() for l in body.split('\n'))
    body = body.replace('CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin.JInstr.', '.')
    body = body.replace('CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin.JOperand.', '.')
    body = body.replace('JInstr.', '.').replace('JOperand.', '.')
    body = body.replace('(reg ', '(.reg ').replace('(imm ', '(.imm ')
    dec[int(k)] = body
def hexlist(bs, ind='    '):
    lines = []
    for i in range(0, len(bs), 16):
        lines.append(ind + ', '.join('0x%02x' % b for b in bs[i:i+16]))
    return '  [ ' + (',\n').join(lines)[4:] + ' ]'
def seg(a, b):
    return '  [ ' + '\n  , '.join(dec[i] for i in range(a, b+1)) + ' ]'
sha = hashlib.sha256(bytes(obj)).hexdigest()
out = f'''/-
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
# The object of `mpn_mul_basecase_am` as literals

`MpnMulAmFront.amRowsObj` is the object the encoder emits for the basecase product over the
one-limb `addmul_1` position, exported without the `ADC` rewrite (`{len(obj)}` bytes, SHA-256
`{sha[:8]}…`). The theorems about the kernel are stated about these bytes, given here as
literals.

## Main results

* `amObj_eq`: the object is the single-leaf ELF object of the encoder's wrapper
  (`ElfObject.buildElfObjectMulti`) around the function bytes `amText`.
* `amText_decode`: those bytes decode to `amDec`: prologue, the outer zero-trip branch, the
  outer head, the inner zero-trip branch, the inner trip (`94` instructions, two `adcx` chains
  each seeded by `bt $0`) and its back edge, the outer tail and its back edge, epilogue.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr decodeLprog)

/-- The bytes of the object `mpn_mul_basecase_am.o` (SHA-256 `{sha}`), as numbers. -/
def amObjN : List Nat :=
{hexlist(obj)}

/-- The bytes of the object `mpn_mul_basecase_am.o`. -/
def amObj : List (BitVec 8) := amObjN.map (BitVec.ofNat 8)

/-- The function bytes of `mpn_mul_basecase_am` (the object's `.text`). -/
def amTextN : List Nat :=
{hexlist(txt)}

/-- The function bytes of `mpn_mul_basecase_am`. -/
def amText : List (BitVec 8) := amTextN.map (BitVec.ofNat 8)

/-- **The object is the encoder's ELF wrapping of `amText`.** -/
theorem amObj_eq :
    amObj = ElfObject.buildElfObjectMulti [{{ name := "mpn_mul_basecase_am", text := amText }}] := by
  kernel_rfl

/-- The prologue: the frame of `112` bytes, the saves, the argument spills and reloads, the
    zero row index in the frame word `0`, the outer count and its zero test. -/
def amPre : List (JInstr 64) :=
{seg(0,24)}

/-- The head of an outer trip: the inner count `un + 1`, the zero inner index and the inner
    count's zero test. -/
def amOHead : List (JInstr 64) :=
{seg(26,32)}

/-- One inner trip: the flush mask, the masked limb and the row scalar, the product (`mulx`),
    chain A (`bt $0` seed, `adcx` of the carry cell, the fused carry-out), chain B (`bt $0`
    seed, `adcx` of `rp[jd + t]`, the fused carry-out), the carry limb, the two stores, the
    index and count steps and the back-edge compare. -/
def amInner : List (JInstr 64) :=
{seg(34,127)}

/-- The tail of an outer trip: the row index step in the frame word `0`, the count step, the
    invariant touches and the back-edge compare. -/
def amOTail : List (JInstr 64) :=
{seg(129,137)}

/-- The epilogue: the callee-saved reloads and the frame release. -/
def amPost : List (JInstr 64) :=
{seg(139,145)}

/-- The decoded program of `mpn_mul_basecase_am`: the prologue (indices `0`–`24`), the outer
    zero-trip branch `je 139` (`25`), the outer head (`26`–`32`), the inner zero-trip branch
    `je 129` (`33`), the inner trip (`34`–`127`) and its back edge `jne 34` (`128`), the outer
    tail (`129`–`137`) and its back edge `jne 26` (`138`), the epilogue (`139`–`145`) and `ret`
    (`146`). -/
def amDec : List RInstr :=
  amPre.map .op ++ [.jcc 4 139] ++ amOHead.map .op ++ [.jcc 4 129] ++ amInner.map .op
    ++ [.jcc 5 34] ++ amOTail.map .op ++ [.jcc 5 26] ++ amPost.map .op ++ [.ret]

/-- **The function bytes of the linked object decode to `amDec`.** -/
theorem amText_decode : decodeLprog amText = some amDec := by
  kernel_rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped
'''
open(sys.argv[2], 'w').write(out)
assert dec[25] == 'JCC 4 139' and dec[33] == 'JCC 4 129' and dec[128] == 'JCC 5 34' and dec[138] == 'JCC 5 26' and dec[146] == 'RET', (dec[25], dec[33])
print(sha)
