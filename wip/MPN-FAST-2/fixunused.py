
import re, sys
f, diag = sys.argv[1], sys.argv[2]
txt = open(diag).read()
ws = re.findall(r':(\d+):(\d+): warning: This simp argument is unused:\n\s+(\S+)', txt)
lines = open(f).read().split('\n')
for ln, col, name in sorted(set((int(a), int(b), c) for a, b, c in ws), reverse=True):
    l = lines[ln - 1]
    c = col - 1
    seg = l[c:]
    if seg.startswith(name + ', '):
        l = l[:c] + seg[len(name) + 2:]
    elif seg.startswith(name + ','):
        l = l[:c] + seg[len(name) + 1:].lstrip()
    elif seg.startswith(name):
        pre = l[:c].rstrip()
        if pre.endswith(','):
            pre = pre[:-1]
        l = pre + seg[len(name):]
    else:
        print('nomatch', ln, col, name, repr(l)); continue
    lines[ln - 1] = l
open(f, 'w').write('\n'.join(lines))
print('fixed', len(ws))
