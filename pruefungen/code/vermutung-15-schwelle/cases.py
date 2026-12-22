"""Step 3 (N < Q) as statements over the reals, decided by z3.  unsat = no counterexample exists.

The third sign pattern is too slow for z3 in one piece, so it is proved there through the bound b^2 used in the text.
Every question runs in its own process with a hard time limit.
"""
import multiprocessing as mp

from z3 import And, Not, Real, Solver

s, e, w, t, T, G, b, m, X = (Real(n) for n in ('sigma', 'e', 'w', 'tau', 'T', 'G', 'b', 'm', 'X'))
v = e * (1 + w)
base = [s >= -1, e > 0, w > -1, T > 0, G > 0]
ge = (-s * w * (1 + w) - w * w) * t * (T + G) >= (1 + w) * ((t * s - e * w) ** 2 + T * G * (v - 1) ** 2)  # N >= Q
inside, edge = t >= T + G, t == T + G
eq = And(s == 0, w == 0, e == 1)
ASK = [
    ('sigma w >= 0, not the equilibrium: N >= Q', base + [inside, s * w >= 0, Not(eq), ge], 'unsat'),
    ('sigma > 0 > w: N >= Q', base + [inside, s > 0, w < 0, ge], 'unsat'),
    ('sigma < 0 < w, step a: b w - w^2/(1+w) > b^2 with 0 < b <= 1', [b > 0, b <= 1, w > 0, b * w * (1 + w) - w * w > b * b * (1 + w)], 'unsat'),
    ('sigma < 0 < w, step b: (tau b + X)^2 <= b^2 tau m, X = e w > 0, tau >= m = T+G > 0', [b > 0, X > 0, m > 0, t >= m, (t * b + X) ** 2 <= b * b * t * m], 'unsat'),
    ('equilibrium: N >= Q', base + [inside, eq, ge], 'sat'),
    ('control tau = (T+G)/20, T = 5, G = 1/2: N >= Q', base + [T == 5, G == .5, t == (T + G) / 20, Not(eq), ge], 'sat'),
    ('control G = -1/2, T = 1, tau = T+G: N >= Q', [s >= -1, e > 0, w > -1, T == 1, G == -.5, edge, Not(eq), ge], 'sat'),
]


def run(i, out):
    z = Solver()
    z.add(*ASK[i][1])
    out.put((i, str(z.check())))


if __name__ == '__main__':
    out, jobs = mp.Queue(), [None] * len(ASK)
    for i in range(len(ASK)):
        jobs[i] = mp.Process(target=run, args=(i, out), daemon=True)
        jobs[i].start()
    for j in jobs:
        j.join(40)
    res = {}
    while not out.empty():
        i, r = out.get()
        res[i] = r
    for i, (n, _, want) in enumerate(ASK):
        r = res.get(i, 'no answer')
        print('ok  ' if r == want else 'FAIL', n, '->', r)
    for j in jobs:
        j.kill()
