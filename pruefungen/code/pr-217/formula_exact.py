"""Exact check of formula (3) and of the algebra behind Theorem 1 (pull request 217), all in Fractions.

Logarithms are kept as independent symbols: V' is linear in ln s_i, ln v_i, ln u_i with rational coefficients.
Direct side: chain rule on V with the model equations. Other side: formula (3) as printed.
Equality of all coefficients at random rational points. Rates differ between cities, P arbitrary (rows sum to 0),
also with zero entries, so also networks that are connected in one direction only.
"""
import random, sys
from fractions import Fraction as Q
from collections import defaultdict
from examples_exact import solve, irreducible

rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
q = lambda a=1, b=60: Q(rnd.randint(a, b), rnd.randint(1, 60))

class L(defaultdict):                                    # linear form: constant + coefficients of log symbols
    def __init__(s, d=()): super().__init__(Q, d)
    def __add__(s, o):
        r = L(s)
        for k, v in o.items(): r[k] += v
        return r
    def __rmul__(s, c): return L({k: c*v for k, v in s.items()})
one = lambda c: L({1: Q(c)})
neg = lambda a: Q(-1)*a

def net(n):
    R = range(n)
    while True:
        P = [[Q(0) if i == j or rnd.random() < .3 else q()/rnd.choice((1, 10, 100)) for j in R] for i in R]
        for i in R: P[i][i] = -sum(P[i])
        S = [[Q(0) if rnd.random() < .4 else q() for j in R] for i in R]
        g, d = [q() for _ in R], [q()/rnd.choice((1, 20, 300)) for _ in R]
        y = [q()/rnd.choice((50, 500, 5000)) for _ in R]
        z = solve([[(d[i] if i == j else 0) - P[i][j] for j in R] for i in R], [g[i]*y[i] for i in R])
        x = [1 - y[i] - z[i] for i in R]
        if min(x) <= 0 or not irreducible([[S[i][j] + (P[i][j] if i != j else 0) for j in R] for i in R]): continue
        f = [(g[i]*y[i] - sum(P[i][j]*y[j] for j in R))/x[i] for i in R]
        ok = all((v > 0 and any(S[i])) or (v == 0 and not any(S[i])) for i, v in enumerate(f))
        if not ok: continue
        W = [[S[i][j]*f[i]/sum(S[i][k]*y[k] for k in R) if any(S[i]) else Q(0) for j in R] for i in R]
        M = [[x[i]*W[i][j] + P[i][j] - (g[i] if i == j else 0) for j in R] for i in R]
        c = solve([[M[i][j] for i in R] for j in range(n - 1)] + [[Q(1)]*n], [Q(0)]*(n - 1) + [Q(1)])
        assert all(sum(c[i]*M[i][j] for i in R) == 0 for j in R) and min(c) > 0
        return P, W, g, d, x, y, z, c

def compare(n, wrong_c=False):
    P, W, g, d, xs, ys, zs, c = net(n); R = range(n)
    if wrong_c: c = [q() for _ in R]
    t = [[rnd.randint(1, 50) for _ in range(3)] for _ in R]
    x, y, z = ([Q(a[k], sum(a)) for a in t] for k in range(3))
    s, v, u = [x[i]/xs[i] for i in R], [y[i]/ys[i] for i in R], [z[i]/zs[i] for i in R]
    k = [d[i]*zs[i]/g[i] for i in R]
    ln = lambda name, i: L({(name, i): Q(1)})
    h = lambda r, lr: one(r - 1) + neg(lr)
    e = lambda r, lr: one(1 - r) + r*lr
    F = [sum(W[i][j]*y[j] for j in R) for i in R]; mv = lambda a, i: sum(P[i][j]*a[j] for j in R)
    dx = [d[i]*z[i] - x[i]*F[i] + mv(x, i) for i in R]
    dy = [x[i]*F[i] - g[i]*y[i] + mv(y, i) for i in R]
    dz = [g[i]*y[i] - d[i]*z[i] + mv(z, i) for i in R]
    left = L()                                           # d/dt of c_i [ x* h(s) + y* h(v) + k z* e(u) ]
    for i in R: left += c[i]*(one((1 - 1/s[i])*dx[i] + (1 - 1/v[i])*dy[i]) + (k[i]*dz[i])*ln('u', i))
    ls, lv, lu = ([ln(a, i) for i in R] for a in 'svu')
    right = L()
    for i in R:
        for j in R:
            right += (-c[i]*xs[i]*W[i][j]*ys[j])*h(s[i]*v[j]/v[i], ls[i] + lv[j] + neg(lv[i]))
            if i != j:
                D = e(u[j], lu[j]) + neg(e(u[i], lu[i])) + (-(u[j] - u[i]))*lu[i]
                right += (-c[i]*P[i][j])*(ys[j]*h(v[j]/v[i], lv[j] + neg(lv[i])) + xs[j]*h(s[j]/s[i], ls[j] + neg(ls[i])) + (k[i]*zs[j])*D)
        right += (-c[i]*d[i]*zs[i])*((1 - x[i])*h(u[i]/s[i], lu[i] + neg(ls[i])) + (1 - xs[i])*e(u[i], lu[i]) + xs[i]*e(s[i], ls[i]))
        cP = sum(c[l]*P[l][i] for l in R); ckP = sum(c[l]*k[l]*P[l][i] for l in R)
        right += (xs[i]*cP)*h(s[i], ls[i]) + (zs[i]*ckP - c[i]*k[i]*mv(zs, i))*e(u[i], lu[i])
        # algebra used after (3)
        if not wrong_c:
            assert cP == c[i]*g[i] - sum(c[l]*xs[l]*W[l][i] for l in R) <= c[i]*(g[i] - xs[i]*W[i][i])
            assert g[i]*(1 - xs[i]) == (g[i] + d[i])*zs[i] - mv(zs, i)
            A = W[i][i]*(1 - zs[i]) >= g[i]; a = cP <= c[i]*W[i][i]*ys[i]; b = ckP <= c[i]*k[i]*(g[i] + d[i])
            B = all(P[j][i] == 0 or k[j]*(-P[i][i] + W[i][i]*ys[i]) <= k[i]*(g[i] + d[i] - P[i][i]) for j in R if j != i)
            ext = g[i]*ys[i] - xs[i]*W[i][i]*ys[i]        # immigration minus emigration of infected plus infection from outside
            assert A == (ext <= W[i][i]*ys[i]**2)
            assert not A or a
            assert not (a and B) or b
            assert (zs[i]*ckP - c[i]*k[i]*mv(zs, i) <= c[i]*d[i]*zs[i]*(1 - xs[i])) == b
            count[A, B, a, b] += 1
    diff = left + neg(right)
    return all(w == 0 for w in diff.values())

if __name__ == '__main__':
    count = defaultdict(int); m = 1500
    ok = sum(compare(rnd.choice((1, 2, 2, 3, 3, 4))) for _ in range(m))
    print(f'formula (3) exactly equal at {ok} of {m} random networks and states')
    bad = sum(compare(rnd.choice((2, 3)), True) for _ in range(300))
    print(f'control, wrong weights c: equal at {bad} of 300')
    print('cities with ((A), (B), (a), (b)):', {k: v for k, v in sorted(count.items())})
    assert ok == m
