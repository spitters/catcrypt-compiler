import sys
S = sys.argv[1]
def lit(name, f, doc):
    lines = [l.split('|',1)[1] for l in open(f'{S}/ex/{f}.txt').read().strip().split('\n')]
    body = ',\n'.join('      ' + l for l in lines)
    return f'/-- {doc} -/\ndef {name} : Lcmd := ([\n{body} ] : List LinstrR).map (fun i => ⟨0, i⟩)\n'
out = open(sys.argv[2]).read()
out = out.replace('@@VIRT@@', lit('amVirtLit', 'virt', 'The virtual body of `amCom`.'))
out = out.replace('@@ALIASED@@', lit('amAliasedLit', 'aliased', 'The virtual body with the accumulator `r5` aliased onto `a0`.'))
out = out.replace('@@CANON@@', lit('amCanonLit', 'canon', 'The canonicalised body.'))
out = out.replace('@@PHYS@@', lit('amPhysLit', 'phys', 'The physical body of the export.'))
out = out.replace('@@FUSED@@', lit('amFusedLit', 'fused', 'The physical body after the `mulx` fusion and the chain fusion.'))
open(sys.argv[3], 'w').write(out)
