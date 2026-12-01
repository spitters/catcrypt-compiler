import re, sys
raw = open(sys.argv[1]).read()
ents = re.split(r'\n(?=\d+: )', raw)
dec = {}
for e in ents:
    k, body = e.split(': ', 1)
    body = ' '.join(l.strip() for l in body.split('\n'))
    for p in ['CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin.JInstr.','CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin.JOperand.','JInstr.','JOperand.']:
        body = body.replace(p, '.')
    body = body.replace('(reg ', '(.reg ').replace('(imm ', '(.imm ')
    dec[int(k)] = body
for name,a,b in [('aS2',67,85),('aS3',86,91),('aS4',92,98),('aS5',99,113),('aS6',114,127)]:
    print(f'/-- Indices `{a}`–`{b}` of the decoded program. -/')
    print(f'def {name} : List (JInstr 64) :=')
    print('  [ ' + '\n  , '.join(dec[i] for i in range(a,b+1)) + ' ]\n')
