"""Test of wave_interval.py + kernel.cpp on a small case (K = 12, Ks = 5): for every basis vector e_k the column (I - A*DF) e_k is computed
with 800 bits from difference quotients of the equations (3), written down here again, and compared with the bounds of the kernel.
usage: test_kernel.py workdir   (after wave_interval.py guess 12 5 workdir)"""
import sys

import numpy as np
from flint import acb, acb_mat, arb, ctx, fmpq

ctx.prec = 800
wd = sys.argv[1]
K, HL, N = map(int, open(wd+'/meta.txt').read().split())
D, dim, m, c = 2*K+1, 3*(2*K+1)+1, fmpq(399, 10), fmpq(5694, 10000)
d = np.load(wd+'/xbar.npz')
Ks = len(d['a'])//2
ex = lambda z: acb(float(z.real), float(z.imag))
rot = lambda k: acb(0, 2*arb.pi()*k/N).exp()


def conv(x, y):
    o = {}
    for i, p in x.items():
        for j, q in y.items(): o[i+j] = o.get(i+j, acb(0))+p*q
    return o


def lin(*t):
    o = {}
    for f, x in t:
        for i, p in x.items(): o[i] = o.get(i, acb(0))+f*p
    return o


def F(l, a, v, P):
    phi1 = {k: z*rot(k) for k, z in conv(P, a).items()}                 # 1/phi = S(Pa)
    dt = lambda x: {k: acb(0, 2*arb.pi()*k)*z for k, z in x.items()}
    one = {0: acb(1)}
    return [lin((1, dt(a)), (-l*m, conv(a, lin((1, phi1), (-1, a))))), lin((1, dt(v)), (-l*m, one), (l*m, conv(phi1, v))),
            lin((1, dt(P)), (-l*c, conv(P, lin((1, v), (-1, P)))))]


X = [acb(float(d['lam']))]+[{k-Ks: ex(z) for k, z in enumerate(d[q])} for q in 'avP']
A = np.fromfile(wd+'/A.bin').reshape(dim, dim, 2)
A = acb_mat(dim, dim, [acb(float(x[0]), float(x[1])) for x in A.reshape(-1, 2)])
g = d['g']


def calA(eta, f):
    r = acb_mat(dim, 1, [eta]+[f[b].get(k, acb(0)) for b in range(3) for k in range(-K, K+1)])
    y = A*r
    return y[0, 0], [{**{k: y[1+b*D+k+K, 0] for k in range(-K, K+1)}, **{k: z/acb(0, 2*arb.pi()*k) for k, z in f[b].items() if abs(k) > K}} for b in range(3)]


F0 = F(*X)
tau = arb(2)**(-300)
RA, RB, RT = (np.fromfile(wd+'/%s.bin' % s) for s in ('RA', 'RB', 'RT'))
RB, RT, RB0 = RB.reshape(4, dim+1), RT.reshape(4, 3, 2*HL), np.fromfile(wd+'/RB0.bin').reshape(4, dim+1)
worst, slack = 0, []


def check(col, bound, exact_expected):
    global worst
    for b in range(len(col)):
        t = float(col[b].upper()); worst = max(worst, t/bound[b] if bound[b] else (0 if t < 1e-60 else 9))      # 1e-60: error of the difference quotient
        if exact_expected and bound[b] > 1e-6: slack.append(bound[b]/float(col[b].lower())-1)


def column(comp, k):
    Y = [X[0]]+[dict(x) for x in X[1:]]
    if comp == 0: Y[0] = Y[0]+tau
    else: Y[comp][k] = Y[comp].get(k, acb(0))+tau
    df = [lin((1/tau, p), (-1/tau, q)) for p, q in zip(F(*Y), F0)]
    s, z = calA(ex(g[k+K]) if comp == 1 and abs(k) <= K else acb(0), df)
    s = -s+(1 if comp == 0 else 0)
    z = [{i: -q for i, q in y.items()} for y in z]
    if comp: z[comp-1][k] = z[comp-1].get(k, acb(0))+1
    return abs(s), z


inside = lambda y: sum((abs(q) for k, q in y.items() if abs(k) <= K), arb(0))
low = 1.                                                               # smallest ratio true / bound on the rows |i| <= K, must be 1 up to rounding


def both(col, j):
    global low
    check([col[0]]+[sum((abs(q) for q in y.values()), arb(0)) for y in col[1]], RB[:, j], False)
    for b, t in enumerate([col[0]]+[inside(y) for y in col[1]]):
        check([t], RB0[b:b+1, j], False)
        if RB0[b, j] > 1e-6: low = min(low, float(t.lower())/RB0[b, j])


both(column(0, 0), 0)
for b in range(3):
    for k in range(-K, K+1): both(column(1+b, k), 1+b*D+k+K)
    for t in range(2*HL):
        k = -(K+HL)+t if t < HL else K+1+t-HL
        s, z = column(1+b, k)
        check([s]+[sum((abs(q) for q in y.values()), arb(0)) for y in z], RT[:, b, t], False)
s, z = calA(acb(0), F0)
blockonly = [abs(s)]+[sum((abs(q) for k, q in y.items() if abs(k) <= K), arb(0)) for y in z]
check(blockonly, RB[:, dim], True)
print('K %d Ks %d: %d columns, largest ratio true column / bound = %.12f (must be <= 1), smallest on the rows |i| <= K %.9f (must be about 1); relative slack of the residual column %s' %
      (K, Ks, 1+3*D+6*HL, worst, low, ['%.1e' % x for x in slack]))
assert worst <= 1 and low > 1-1e-6
