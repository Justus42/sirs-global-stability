"""Compares the definitions used in ShortStatement.lean with those of the same name in ChallengeAgeSIRS.lean, text
without comments. Usage: compare_defs.py PATH/TO/lean"""
import re, sys
L = sys.argv[1]
def blocks(f):
    s = re.sub(r'/-.*?-/', '', open(f, encoding='utf-8').read(), flags=re.S); s = re.sub(r'--.*', '', s)
    out = {}
    for p in re.split(r'\n(?=(?:noncomputable |@\[|def |structure |theorem |abbrev |end |namespace |section))', s):
        m = re.match(r'(?:noncomputable )?(?:def|structure|abbrev) (\S+)', p)
        if m: out[m[1]] = ' '.join(p.split())
    return out
A = L + '/SIRS/AgeStructure/'
own = {**blocks(A + 'Statement.lean'), **blocks(A + 'UniqueStatement.lean')}; ch = blocks(L + '/ChallengeAgeSIRS.lean')
bad = 0
for n in 'Params survival pop βext Valid Separable force L1 nextGen HasR0 IsEquilibriumAE IsEndemicAE'.split():
    same = own[n] == ch[n]; bad += not same
    print(n, 'identical' if same else 'DIFFERENT\n  ' + own[n] + '\n  ' + ch[n])
sys.exit(bad > 0)
