"""Own negative controls. One number or one line is changed in a copy of a generated or written file; the
unchanged Lean proof must then fail. Unlike controls.py of the author, the theorem is not replaced by `= false`:
the original text of the check is compiled. Usage: falsify.py LEAN_PROJECT"""
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

lean = Path(sys.argv[1]).resolve(); F = lean/'SIRS/Unordered/Counterexample/CertificateData'; HEX = re.compile(r'0x[0-9a-f]+')
P = 'public import SIRS.Unordered.Counterexample.CertificateData.'


def body(name): t = (F/f'{name}.lean').read_text(); return t[t.index('@[expose] public section')+len('@[expose] public section'):]


def imports(name): return [l for l in (F/f'{name}.lean').read_text().splitlines() if l.startswith('public import')]


def add(i, d):
    def f(t):
        m = list(HEX.finditer(t))[i]; return t[:m.start()] + hex(int(m.group(), 16) + d) + t[m.end():]
    return f


def swap(i, j):
    def f(t):
        m = list(HEX.finditer(t)); a, b = m[i], m[j]
        return t[:a.start()] + b.group() + t[a.end():b.start()] + a.group() + t[b.end():]
    return f


def sub(a, b):
    def f(t): assert t.count(a) == 1, (a, t.count(a)); return t.replace(a, b)
    return f


same = lambda t: t
# (what, changed file, change, file with the check, must it fail)
T = [('nothing changed', 'WaveData4', same, 'WaveOk4', False), ('nothing changed', 'Start7', same, 'VarOk6', False),
     ('nothing changed', 'InverseEnd', same, 'MatrixOk', False),
     ('piece 0: z of pair 13, constant term, by 2^-45', 'WaveData0', add(6*13, 1 << 23), 'WaveOk0', True),
     ('piece 4: q of pair 199, coefficient of t^2, by 2^-45', 'WaveData4', add(6*199+1, 1 << (144+23)), 'WaveOk4', True),
     ('piece 7: coefficient 1/(qz) of pair 0 by 2^-26', 'WaveData7', add(2, 1 << 10), 'WaveOk7', True),
     ('piece 2: z of pairs 50 and 51 exchanged', 'WaveData2', swap(300, 306), 'WaveOk2', True),
     ('piece 6: derivative at the end, pair 150, by 2^-36 (last digit)', 'Start7', add(300, 1), 'VarOk6', True),
     ('last column of the inverse, entry 200, by 2^4', 'InverseEnd', add(0, 1 << (48*200 + 17)), 'MatrixOk', True),
     ('last column of the inverse replaced by 0', 'InverseEnd', lambda t: HEX.sub('0x0', t), 'MatrixOk', True),
     ('inverse: two columns exchanged', 'Inverse3', swap(0, 2), 'MatrixOk', True)]


def run(c):
    what, changed, change, check, bad = c
    imp = sorted((set(imports(check)) | set(imports(changed))) - {P + changed})
    text = body(changed); new = change(text); assert (new == text) == (change is same)
    with tempfile.TemporaryDirectory() as d:
        f = Path(d)/'Falsified.lean'; f.write_text('module\n\n' + '\n'.join(imp) + '\n\n@[expose] public section\n' + new + '\n' + body(check))
        p = subprocess.run(['lake', 'env', 'lean', str(f)], cwd=lean, capture_output=True, text=True)
    out = (p.stdout + p.stderr).replace('\n', ' '); right = ('proposition' in out and 'is false' in out) or ('(kernel) application type mismatch' in out and 'argument has type   true = true' in out and '+kernel' not in out.split('error')[0])
    ok = (p.returncode != 0 and right) if bad else p.returncode == 0
    return ok, f"{'ok' if ok else 'UNEXPECTED'}, {'rejected' if p.returncode else 'accepted'}: {what}" + ('' if ok else ' -- ' + out[:600])


with ThreadPoolExecutor(2) as pool: R = list(pool.map(run, T))
print('\n'.join(r for _, r in R)); sys.exit(not all(o for o, _ in R))
