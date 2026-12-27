"""Exact checks (rational arithmetic only) of the two numerical inequalities of SATZ.md. b(w) = w ln w - w + 1.

Lemma 5 (X, Lambda):  P(d,x) = (1-d+x) b(1-d) + (1-d) x^2/X - x d (1 - (1+x/X)/Lambda) > 0   for 0 < x <= d < 1.
  b(1-d) >= sum_{n=2}^{N} d^n/(n(n-1)) (all terms of the series are positive). With x = f d: P >= d^2 q(d,f), q a polynomial.
Lemma 6:  k E1/q + (1-k)^2/(2-kq) > (q - ln(1+q))/q^2  for 0 < k <= 1, 0 < q <= 2, (k,q) != (1,2),  E1 = 1-exp(-E), E = q/(k(1+q)).
  1-exp(-E) >= 1 - 1/(1+E+E^2/2),  ln(1+q) >= 3q(2+q)/(6+6q+q^2) (both proved in SATZ.md); then a polynomial inequality in (q,k).
A polynomial whose Bernstein coefficients on a box are all >= 0, with no edge consisting of zeros only, is > 0 on the box except
possibly at corners with coefficient 0. Controls (larger Lambda for the first three pairs, larger range of q) must fail.   --search: largest integer Lambda.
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
def scale(p, c): return {k: a * c for k, a in p.items()}

def poly5(X, lam):
    """q(d,f); keys (power of d, power of f)"""
    N = max(12, int(lam) + 2)                                                   # d -> 1 needs 1-1/N > 1-1/Lambda
    B = {(n - 2, 0): Fr(1, n * (n - 1)) for n in range(2, N + 1)}               # b(1-d)/d^2
    return add(mul({(0, 0): Fr(1), (1, 0): Fr(-1), (1, 1): Fr(1)}, B), {(0, 2): 1 / X, (1, 2): -1 / X}, {(0, 1): -(1 - 1 / lam), (1, 2): 1 / (X * lam)})

def poly6(top):
    """variables (q/top, k); left side minus right side times the positive common denominator"""
    q, k, one = {(1, 0): top}, {(0, 1): Fr(1)}, {(0, 0): Fr(1)}
    A = mul(k, add(one, q))                                                     # E = q/A
    den1 = add(mul(A, A), mul(q, A), scale(mul(q, q), Fr(1, 2)))                # A^2 (1+E+E^2/2)
    num1 = mul(k, add(A, scale(q, Fr(1, 2))))                                   # k E1/q = num1/den1
    den2 = add(scale(one, 2), scale(mul(k, q), -1)); m = add(one, scale(k, -1)); num2 = mul(m, m)
    den3 = add(scale(one, 6), scale(q, 6), mul(q, q)); num3 = add(scale(one, 3), q)
    return add(mul(mul(num1, den2), den3), mul(mul(num2, den1), den3), scale(mul(mul(num3, den1), den2), -1))

def bernstein(q, box):
    (a, b), (c, e) = box; D = max(i for i, _ in q); F = max(j for _, j in q)
    p = [[Fr(0)] * (F + 1) for _ in range(D + 1)]
    for (i, j), k in q.items():
        for r in range(i + 1):
            cr = k * comb(i, r) * a ** (i - r) * (b - a) ** r
            if cr:
                for t in range(j + 1): p[r][t] += cr * comb(j, t) * c ** (j - t) * (e - c) ** t
    h = [[sum(Fr(comb(i, r), comb(D, r)) * p[r][t] for r in range(i + 1)) for t in range(F + 1)] for i in range(D + 1)]
    return [[sum(Fr(comb(j, t), comb(F, t)) * h[i][t] for t in range(j + 1)) for j in range(F + 1)] for i in range(D + 1)]

def check(q, maxdepth):
    todo = [(((Fr(0), Fr(1)), (Fr(0), Fr(1))), 0)]; done = 0; zeros = set()
    while todo:
        ((a, b), (c, e)), k = todo.pop(); m, n = (a + b) / 2, (c + e) / 2
        if sum(z * m ** i * n ** j for (i, j), z in q.items()) <= 0: return False, done, 'negative at (%.4f, %.4f)' % (m, n)
        B = bernstein(q, ((a, b), (c, e)))
        if min(map(min, B)) >= 0:
            assert all(any(edge) for edge in (B[0], B[-1], [r[0] for r in B], [r[-1] for r in B])), 'zero edge'
            done += 1; zeros |= {(float(x), float(y)) for i, x in ((0, a), (-1, b)) for j, y in ((0, c), (-1, e)) if B[i][j] == 0}
        elif k >= maxdepth: return False, done, 'undecided near (%.4f, %.4f)' % (m, n)
        else: todo += [((x, y), k + 1) for x in ((a, m), (m, b)) for y in ((c, n), (n, e))]
    return True, done, 'corners with value 0: ' + str(sorted(zeros))

if __name__ == '__main__':
    if '--search' in sys.argv:
        for X, hi in ((Fr(2), 20), (Fr(3, 2), 30), (Fr(1), 40)):
            lo = 1
            while hi - lo > 1:
                m = (lo + hi) // 2
                if check(poly5(X, Fr(m)), 5)[0]: lo = m
                else: hi = m
            print('X =', X, 'largest integer Lambda proved:', lo, flush=True)
        sys.exit()
    good = True
    for X, lam, bad in ((Fr(2), 8, 9), (Fr(1), 20, 26), (Fr(1, 2), 80, 90), (Fr(1, 4), 300, None)):
        r = check(poly5(X, Fr(lam)), 6); c = check(poly5(X, Fr(bad)), 6) if bad else (False, 0, ""); good &= r[0] and not c[0]
        print(f'Lemma 5, R0 <= {1+X}, Lambda = {lam}: proved = {r[0]}, boxes = {r[1]}, {r[2]}' + (f'\n   control Lambda = {bad}: proved = {c[0]}, {c[2]}' if bad else ''), flush=True)
    r, c = check(poly6(Fr(2)), 9), check(poly6(Fr(4)), 7); good &= r[0] and not c[0]
    print(f'Lemma 6, q <= 2: proved = {r[0]}, boxes = {r[1]}, {r[2]}\n   control q <= 4: proved = {c[0]}, {c[2]}')
    sys.exit(0 if good else 1)
