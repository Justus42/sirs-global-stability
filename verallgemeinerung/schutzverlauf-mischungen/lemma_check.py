"""Exact check (rational arithmetic only) of the two-variable inequality of Lemma 3.

For 0 < X <= 1, Lambda >= 1, b(w) = w ln w - w + 1, claim for 0 < x <= d < 1:

    P(d,x) = (1-d+x) b(1-d) + (1-d) X b(1+x/X) - x d (1 - (1+x/X)/Lambda) > 0 .

Lower bounds used: b(1-d) >= sum_{n=2}^{N} d^n/(n(n-1))        (all terms of the series are positive),
                   N = max(12, Lambda+2), since d -> 1 needs 1-1/N > 1-1/Lambda,
                   b(1+r) >= r^2/(2(1+r/3)) for r >= 0          (Bernstein's inequality).
With x = f d:  (1+x/(3X)) P >= d^2 q(d,f), q a polynomial with rational coefficients.
If all Bernstein coefficients of q on a box are >= 0 and no edge of the box has only zeros, then q > 0 on
the box except possibly at corners with coefficient 0. Control: the check must fail for Lambda slightly larger.
Usage: python3 lemma_check.py [--search]
"""
from fractions import Fraction as Fr
from math import comb
import sys

def mul(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), c in q.items(): r[i + k, j + l] = r.get((i + k, j + l), 0) + a * c
    return r
def add(*ps):
    r = {}
    for p in ps:
        for k, a in p.items(): r[k] = r.get(k, 0) + a
    return r

def poly(X, lam):
    """q(d,f); keys (power of d, power of f)"""
    N = max(12, int(lam) + 2); one = Fr(1); s = {(0, 0): one, (1, 0): -one}; x = {(1, 1): one}
    den = {(0, 0): one, (1, 1): 1 / (3 * X)}                                    # 1 + x/(3X)
    B = {(n - 2, 0): Fr(1, n * (n - 1)) for n in range(2, N + 1)}               # b(1-d)/d^2
    t1 = mul(mul(add(s, x), B), den)
    t2 = mul(s, {(0, 2): 1 / (2 * X)})                                          # (1-d) X r^2/2 / d^2
    t3 = mul({(0, 1): -(1 - Fr(1) / lam), (1, 2): 1 / (X * lam)}, den)          # -(x d/d^2)(1-(1+x/X)/lam)
    return add(t1, t2, t3)

def bernstein(q, box):
    (a, b), (c, e) = box
    D = max(i for i, _ in q); F = max(j for _, j in q)
    p = [[Fr(0)] * (F + 1) for _ in range(D + 1)]
    for (i, j), k in q.items():
        for r in range(i + 1):
            cr = k * comb(i, r) * a ** (i - r) * (b - a) ** r
            if cr:
                for t in range(j + 1): p[r][t] += cr * comb(j, t) * c ** (j - t) * (e - c) ** t
    h = [[sum(Fr(comb(i, r), comb(D, r)) * p[r][t] for r in range(i + 1)) for t in range(F + 1)] for i in range(D + 1)]
    return [[sum(Fr(comb(j, t), comb(F, t)) * h[i][t] for t in range(j + 1)) for j in range(F + 1)] for i in range(D + 1)]

def value(q, d, f): return sum(k * d ** i * f ** j for (i, j), k in q.items())

def check(X, lam, maxdepth=6):
    q = poly(X, lam); todo = [(((Fr(0), Fr(1)), (Fr(0), Fr(1))), 0)]; done = 0; zeros = set()
    while todo:
        ((a, b), (c, e)), k = todo.pop(); m, n = (a + b) / 2, (c + e) / 2
        if value(q, m, n) <= 0: return False, done, 'bound negative at d=%.4f f=%.4f' % (m, n)
        B = bernstein(q, ((a, b), (c, e)))
        if min(map(min, B)) >= 0:
            assert all(any(edge) for edge in (B[0], B[-1], [r[0] for r in B], [r[-1] for r in B])), 'zero edge'
            done += 1
            zeros |= {(d, f) for i, d in ((0, a), (-1, b)) for j, f in ((0, c), (-1, e)) if B[i][j] == 0}
        elif k >= maxdepth: return False, done, 'undecided near d=%.4f f=%.4f' % (m, n)
        else: todo += [((x, y), k + 1) for x in ((a, m), (m, b)) for y in ((c, n), (n, e))]
    return True, done, 'zero corners (d,f): ' + str(sorted((float(x), float(y)) for x, y in zeros))

if __name__ == '__main__':
    if '--search' in sys.argv:
        for X in (Fr(1), Fr(3, 4), Fr(1, 2), Fr(1, 4), Fr(1, 5), Fr(1, 10)):
            lo, hi = 1, 400
            while hi - lo > 1:
                m = (lo + hi) // 2
                if check(X, Fr(m), 4)[0]: lo = m
                else: hi = m
            print('X =', X, 'largest integer Lambda proved:', lo, flush=True)
        sys.exit()
    good = True
    for X, lam, bad in ((Fr(1), 8, 9), (Fr(1, 2), 20, 24), (Fr(1, 4), 50, 75)):
        ok, n, info = check(X, Fr(lam)); ok2, _, info2 = check(X, Fr(bad)); good &= ok and not ok2
        print(f'R0 <= {1+X}: Lambda = {lam}: proved = {ok}, boxes = {n}, {info}'); print(f'   control Lambda = {bad}: proved = {ok2}, {info2}')
    sys.exit(0 if good else 1)
