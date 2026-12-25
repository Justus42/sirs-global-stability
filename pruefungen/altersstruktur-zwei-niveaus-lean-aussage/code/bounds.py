"""Reviewer's program 1: do the thresholds 1/7 and 1/1100 keep the level inside its window?

Written from LevelsStatement.lean only; shares no code with the author's programs.

A cohort is in state (s, i, r), as parts of the people of its age. At time t0 it has any age and differs from
the equilibrium state of this age by at most eps in s, i and r (sum 0). After t0 the level J is ANY function
with values in the window [L, U]. The result encloses
    P = part infected while in ages 22-23 (weight 1/40)  and  Q = part infected in ages 44-70 (weight 4).
Then the level lies in P/40 + 4 Q at all later times as long as J stayed in the window. If that is strictly
inside [L, U], the level never leaves the window (continuity).

In every stage one rate is active, so the final state is affine in each of exp(-remaining exposure) and in
the deviation: it is enough to try the corners. Start ages and the equilibrium level are cut into cells and
treated as intervals (floats, widened by PAD). The susceptibility 1e-8 at the other ages is added as an error.
"""
import itertools, sys
import numpy as np

PAD = 1e-12
class I:                                  # vectorised interval
    def __init__(s, lo, hi=None): s.lo = np.asarray(lo, float); s.hi = s.lo if hi is None else np.asarray(hi, float)
    def __add__(a, b): b = iv(b); return I(a.lo + b.lo - PAD, a.hi + b.hi + PAD)
    __radd__ = __add__
    def __neg__(a): return I(-a.hi, -a.lo)
    def __sub__(a, b): return a + (-iv(b))
    def __rsub__(a, b): return iv(b) + (-a)
    def __mul__(a, b):
        b = iv(b); p = [a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi]
        return I(np.minimum.reduce(p) - PAD, np.maximum.reduce(p) + PAD)
    __rmul__ = __mul__
def iv(x): return x if isinstance(x, I) else I(x)
def exp(x): x = iv(x); return I(np.exp(x.lo) - PAD, np.exp(x.hi) + PAD)

# stage: (active rate, integral of it); infection stages: integral is multiplied by J
ST = [('b', 1.), ('g', 8.), ('b', 400.), ('w', 8.), ('g', 8.), ('b', 1.), ('-', 0.)]
AGES = ['0-20', '20-21', '21-22', '22-23', '23-24', '24-44', '44-70']
def step(kind, x, st):
    """Exact effect of an active rate with integral x."""
    s, i, r = st
    if kind == '-': return st
    e = exp(-iv(x)); f = 1 - e
    if kind == 'b': return s*e, i + s*f, r
    if kind == 'g': return s, i*e, r + i*f
    return s + r*f, i, r*e

def equilibrium(k, th, J):
    st = (I(1.), I(0.), I(0.))
    for j in range(k): st = step(ST[j][0], ST[j][1]*J if ST[j][0] == 'b' else ST[j][1], st)
    q = ST[k][1]*th
    return step(ST[k][0], q*J if ST[k][0] == 'b' else q, st)

def run(eps, L, U, Jlo, Jhi, nth=1500, nJ=120, verbose=True):
    t = np.linspace(0, 1, nth + 1); g = np.linspace(Jlo, Jhi, nJ + 1)
    th = I(t[:-1][:, None], t[1:][:, None]); J = I(g[:-1][None], g[1:][None])
    Pm, PM, Qm, QM = 9, -9, 9, -9; where = {}
    for k in range(7):
        x0 = equilibrium(k, th, J)
        for d in set(itertools.permutations((eps, -eps, 0.))):
            x = tuple(a + b for a, b in zip(x0, d))
            exposed = [j for j in range(k, 7) if ST[j][0] == 'b']
            for c in itertools.product((L, U), repeat=len(exposed)):
                y = x; cc = dict(zip(exposed, c))
                for j in range(k, 7):
                    rest = ST[j][1]*(1 - th) if j == k else iv(ST[j][1])
                    if j == 3: Pm, PM = min(Pm, y[1].lo.min()), max(PM, y[1].hi.max())
                    y = step(ST[j][0], rest*cc[j] if j in cc else rest, y)
                lo, hi = y[1].lo.min(), y[1].hi.max()
                a = where.get(k, (9, -9)); where[k] = (min(a[0], lo), max(a[1], hi))
                Qm, QM = min(Qm, lo), max(QM, hi)
    # newborns after t0 have no deviation; they are covered by k = 0, theta = 0
    tiny = 2*4.025*(5*29e-8)              # effect of the susceptibility 1e-8 on both cohorts
    P1, Q1 = min(PM, 1.), min(QM, 1.)
    lo, hi = Pm/40 + 4*Qm - tiny, P1/40 + 4*Q1 + tiny
    if verbose:
        for k in where: print(f'   age at t0 {AGES[k]:>6}: Q in [{where[k][0]:.5f}, {where[k][1]:.5f}]')
    return lo, hi

def G(J):
    st = (I(1.), I(0.), I(0.)); P = None
    for j in range(7):
        if j == 3: P = st[1]
        st = step(ST[j][0], ST[j][1]*J if ST[j][0] == 'b' else ST[j][1], st)
    return P*(1/40) + 4*st[1]

if __name__ == '__main__':
    print('Positive control: eps = 0 must reproduce windows that map into themselves')
    for L, U in ((1/50, 1/20), (3, 5)): print('  ', (L, U), run(0., L, U, L, U, verbose=False))
    print('Equilibria (sign of G(J) - J, error of the 1e-8 ages 1.2e-5 included):')
    for a, b in ((.0288, .0289), (.3218, .3220), (3.825, 3.826)):
        d = [G(iv(x)) - x for x in (a, b)]
        print(f'   {a} .. {b}: G-J in [{d[0].lo:.2e},{d[0].hi:.2e}] and [{d[1].lo:.2e},{d[1].hi:.2e}]')
    for name, eps, L, U, br in (('low', 1/1100, 1/50, 1/20, (.0288, .0289)), ('high', 1/7, 3., 5., (3.825, 3.826))):
        for txt, (a, b) in (('equilibrium level anywhere in the window', (L, U)), ('equilibrium level bracketed', br)):
            print(f'{name}, eps = {eps:.6f}, {txt}')
            lo, hi = run(eps, L, U, a, b)
            print(f'   level stays in [{lo:.5f}, {hi:.5f}], window [{L}, {U}]:', 'INSIDE' if L < lo and hi < U else 'NOT SHOWN')
        a, b = eps, 1.
        for _ in range(16):
            m = (a + b)/2; lo, hi = run(m, L, U, *br, nth=400, nJ=1, verbose=False)
            if L < lo and hi < U: a = m
            else: b = m
        print(f'   largest eps for which this argument works: {a:.5f}')
    e = np.exp(-8)
    print('R0 without the 1e-8 ages:', (e + 400)/40 + 4*(e*(e + 400) + 1))
