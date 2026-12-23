"""Negative controls: one number is falsified, and the kernel must find that the check gives `false`.
Usage: controls.py LEAN_PROJECT. Needs the built modules; writes only to a temporary folder."""
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

lean = Path(sys.argv[1]).resolve(); folder = lean / 'SIRS' / 'Unordered' / 'Counterexample' / 'CertificateData'
MOD = 'SIRS.Unordered.Counterexample.CertificateData.'
INV = 'inverse0 ++ inverse1 ++ inverse2 ++ inverse3'
literal = re.compile('0x[0-9a-f]+')


def falsify(module, index, change):
    """The definition in a generated file with the literal number `index` changed, under the name `bad`."""
    text = (folder / f'{module}.lean').read_text(); body = text[text.index('def '):text.index('\n\nend SIRS')]
    m = list(literal.finditer(body))[index]
    body = body[:m.start()] + hex(int(m.group(), 16) + change) + body[m.end():]
    return re.sub(r'^def \w+', 'def bad', body)


# name, imports, falsified module, number of the literal, change, statement
controls = [
    ('z of pair 70 on piece 3, constant term, by 2^-40', ['WaveData3'], 'WaveData3', 6*70, 1 << 28,
     'pieceW (bad.map item) = false'),
    ('q of pair 0 on piece 5, coefficient of t, by 2^-40', ['WaveData5'], 'WaveData5', 1, 1 << (72 + 28),
     'pieceW (bad.map item) = false'),
    ('derivative after piece 3, one entry of pair 12, by 2^-36', ['WaveData3', 'Start3', 'Start4'], 'Start4', 24, 1 << 80,
     'pieceV (rows (wave3.map item) start3) start3 bad = false'),
    ('derivative before piece 3, one entry of pair 12, by 2^-36', ['WaveData3', 'Start3', 'Start4'], 'Start3', 24, 1 << 80,
     'pieceV (rows (wave3.map item) bad) bad start4 = false'),
    ('inverse, one entry of the column of pair 60, by 1/8', ['MatrixOk'], 'Inverse1', 20, 1 << (48*7 + 10),
     f'matrixOk (mitems ({INV.replace("inverse1", "bad")}) start8) speeds inverseEnd boundEnd = false'),
    ('link from piece 2 to piece 3, z of pair 70 by 2^-68', ['WaveData2', 'WaveData3'], 'WaveData3', 6*70, 1,
     'all2 linkOk (wave2.map item) (bad.map item) = false'),
]


def run(control):
    name, imports, module, index, change, statement = control
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / 'Control.lean'
        f.write_text(''.join(f'import {MOD}{i}\n' for i in imports) + 'namespace SIRS.Unified.Unordered.Counterexample.Cert\n'
                     + falsify(module, index, change) + f'\ntheorem rejected : {statement} := by decide +kernel\n'
                     '#print axioms rejected\n')
        p = subprocess.run(['lake', 'env', 'lean', str(f)], cwd=lean, capture_output=True, text=True)
    ok = p.returncode == 0 and 'sorryAx' not in p.stdout and "'SIRS.Unified.Unordered.Counterexample.Cert.rejected'" in p.stdout
    return ok, f"{'ok, rejected' if ok else 'CONTROL FAILED'}: {name}" + ('' if ok else p.stdout[:500])


with ThreadPoolExecutor(3) as pool: results = list(pool.map(run, controls))
print('\n'.join(r for _, r in results))
sys.exit(not all(ok for ok, _ in results))
