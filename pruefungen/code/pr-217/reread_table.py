"""Second reading: takes the exact fractions from the text of SATZ.md itself (section 5) and runs the exact checks.

usage: git show 3e438c404299a2ff2de1e190bd65a5d3a20abba5:verallgemeinerung/umzug/SATZ.md | python3 reread_table.py
"""
import re, sys
from fractions import Fraction as Q
from examples_exact import check, I
text = sys.stdin.read(); part = text.split('**Exakte Parameter.**')[1].split('Daraus folgt')[0]
num = lambda s: (lambda a: Q(a[0])/(Q(a[1]) if len(a) > 1 else 1))([str(10**int(t.split('^')[1])) if '^' in t else t.replace('.', '') for t in s.split('/')])
share = {'E1': [[Q(1), Q(0)]]*2, 'E1b': [[Q(99, 100), Q(1, 100)]]*2, 'E1c': [[Q(99, 100), Q(1, 100)]]*2}
seen = []
for row in part.splitlines():
    if not row.startswith('| **'): continue
    names, d, p, y = [c.strip() for c in row.strip('|').split('|')]
    vec, den = re.match(r'\((.*)\)/(\S+)', y).groups(); y = [Q(v.strip())/num(den) for v in vec.split(',')]
    n = len(y); P = [[Q(0)]*n for _ in range(n)]
    for item in p.split(','):
        *idx, val = [s.strip() for s in item.split('=')]
        for k in idx: P[int(k[2]) - 1][int(k[3]) - 1] = num(val)
    for i in range(n): P[i][i] = -sum(P[i])
    for name in re.findall(r'\*\*(\w+)\*\*', names):
        seen.append(name); check(name, P, num(d), y, share.get(name, I(n)), 2)
print('read from the text and confirmed:', seen)
