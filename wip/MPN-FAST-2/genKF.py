"""Generate <Kernel>FBytesValue and <Kernel>FLinkedCorrect from run 1's modules.
argv: S cfg-name"""
import re, sys, json
S, cfgname = sys.argv[1], sys.argv[2]
X = '/home/user/catcrypt-compiler/CatCrypt/Crypto/SecureCompilation/X86Backend/'
C = json.load(open(f'{S}/gen/{cfgname}.json'))
src = open(X + C['bv'] + '.lean').read()
# 1. header opens of run 1's module
_ls = src.split('\n')
_op = []
for _i, _l in enumerate(_ls):
    if _l.startswith('open '):
        _op.append(_l)
        _j = _i + 1
        while _j < len(_ls) and _ls[_j].startswith('  ') and not _ls[_j].strip().startswith(('--', '/-')):
            _op.append(_ls[_j]); _j += 1
opens = '\n'.join(_op)
# 2. segments section and the trip / loop / halts sections
seg = src[src.index(C['seg_start']): src.index(C['seg_end'])]
def start(m):
    i = src.index(m)
    if m.startswith('theorem '):
        j = src.rfind('/--', 0, i)
        if j != -1 and src.rfind('\n\n', j, i) == -1:
            i = j
    return i
trip = src[start(C['trip_start']): src.index(C['trip_end'], start(C['trip_start']))]
loop = src[src.index(C['loop_start']): src.index(C['loop_end'], src.index(C['loop_start']))]
halts = src[start(C['halts_start']): src.index('end CatCrypt')]
# keep only the segment defs/lemmas that contain adc, renamed
segF = seg.replace('.adc "', '.adcx "')
reps = [(r'\b' + a + r'\b', a + 'F') for a in C['adc_segs'] + C.get('extra_segs', [])] + \
       [(r'\b' + a + r'_run\b', a + 'F_run') for a in C['adc_segs'] + C.get('extra_segs', [])]
body = trip + '\n/-! ## 3. The loop -/\n\n' + loop + '/-! ## 4. The run of the program -/\n\n' + halts
breps = reps + [(r'\b' + C['body'] + r'_eq\b', C['body'] + 'F_eq'), (r'\b' + C['body'] + r'\b', C['bodyF']),
        (r'\b' + C['dec'] + r'_(\w+)\b', C['decF'] + r'_\1'), (r'\b' + C['dec'] + r'\b', C['decF'])] + \
       [(r'\b' + t + r'\b', t.replace('_', 'F_', 1)) for t in C['thms']] + \
       [(r'\breach_body\b', 'reachF_body'), (r'\breach_pre\b', 'reachF_pre'), (r'\breach_post\b', 'reachF_post')]
for a, b in breps:
    body = re.sub(a, b, body)
for a, b in reps:
    segF = re.sub(a, b, segF)
segF = re.sub(r'\b' + C['body'] + r'_eq\b', C['body'] + 'F_eq', segF)
segF = re.sub(r'\b' + C['body'] + r'\b', C['bodyF'], segF)
# proof adaptations: adc lemmas -> adcx
for a, b in C.get('proof_reps', []):
    segF = segF.replace(a, b)
segF = segF.replace('adc_zero', 'adcx_zero').replace('adc_word', 'x86_ADCX_eq').replace('flA_adc_cf, adc_cf, ', 'x86_ADCX_eq, ')
def fix_simp(m):
    t = m.group(0)
    t = re.sub(r'\bflA_adc_cf,\s*', '', t)
    t = re.sub(r'\badc_cf,\s*', '', t)
    if re.search(r'\beA_adcx\b', t):
        t = re.sub(r'\beA_adc,\s*', '', t)
    else:
        t = re.sub(r'\beA_adc\b', 'eA_adcx', t)
    return t
segF = re.sub(r'simp only \[[^\]]*\]', fix_simp, segF)
# drop segment pieces not in adc_segs? keep only defs/theorems mentioning F names or Body_eq
blocks = re.split(r'\n(?=(?:/--|def |theorem ))', segF)
keep = [b for b in blocks if (C['adc_segs'] and re.search(r'\b(' + '|'.join(x + 'F' for x in C['adc_segs']) + r')\b', b) and not b.startswith('theorem ' + C['body'] + 'F_eq')) or C['body'] + 'F_eq' in b]
segF = '\n'.join(keep)
mod = C['mod']
hdr = f'''/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.{C['shippedF']}
public import CatCrypt.Crypto.SecureCompilation.X86Backend.{C['bv']}
{C.get('extra_imports', '')}
@[expose] public section

set_option autoImplicit false

/-!
# {C['title']} without the `ADC` rewrite on the address machine

The decoded program `{C['shippedF']}.{C['decF']}` has run 1's prologue and epilogue and a trip that
differs from run 1's (`{C['bv']}`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` ({', '.join('`' + x + 'F`' for x in C['adc_segs'])}). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* {', '.join('`' + x + 'F_run`' for x in C['adc_segs'])}: the segments with `adcx`.
* {', '.join('`' + t.replace('_', 'F_', 1) + '`' for t in C['thms'])}: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.{mod}

{opens}
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['shipped']} ({C['pre']} {C['post']})
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['shippedF']}
open CatCrypt.Crypto.SecureCompilation.X86Backend.{C['bv']}

/-! ## 1. The segments with `adcx` -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

'''
out = hdr + C.get('extra_text', '') + segF + '\n\n/-! ## 2. One trip -/\n\n' + body + f'end CatCrypt.Crypto.SecureCompilation.X86Backend.{mod}\n'
# the run-1 module opens its own Shipped module: refer to the run-1 shipped names unqualified
open(X + mod + '.lean', 'w').write(out)
print('wrote', mod, len(out.split('\n')))
