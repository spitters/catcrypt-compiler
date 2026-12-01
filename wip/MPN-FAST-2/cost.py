import os, re, resource, subprocess, sys
S = '/tmp/claude-0/-home-user/d8cd88a8-2ddc-5a4e-b0f0-ba383acc795b/scratchpad'
mods = open(S + '/newmods.txt').read().split()
lp = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd='/home/user/CatCrypt', capture_output=True, text=True,
                    env=dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])).stdout.strip()
out = open(S + '/cost.tsv', 'w')
for m in mods:
    env = dict(os.environ, LEAN_PATH=lp, LEAN_NUM_THREADS='1', PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
    pid = os.fork()
    if pid == 0:
        fd = os.open(S + '/costlogs/' + os.path.basename(m) + '.log', os.O_WRONLY | os.O_CREAT | os.O_TRUNC)
        os.dup2(fd, 1); os.dup2(fd, 2)
        os.chdir('/home/user/catcrypt-compiler')
        os.execvpe('lean', ['lean', '--profile', '-o', '/dev/null', m], env)
    _, status, ru = os.wait4(pid, 0)
    log = open(S + '/costlogs/' + os.path.basename(m) + '.log').read()
    def tot(key):
        ms = 0.0
        for v, unit in re.findall(key + r' took ([0-9.]+)(ms|s)', log):
            ms += float(v) * (1000 if unit == 's' else 1)
        return ms
    imp = tot('import')
    cum = log[log.find('cumulative profiling times'):] if 'cumulative profiling times' in log else ''
    elab = 0.0
    for name, v, unit in re.findall(r'\n\s+([a-zA-Z .]+?) ([0-9.]+)(ms|s)', cum):
        if name.strip() != 'import':
            elab += float(v) * (1000 if unit == 's' else 1)
    out.write(f'{m}\t{int(elab)}\t{int(imp)}\t{ru.ru_maxrss // 1024}\t{status}\n'); out.flush()
