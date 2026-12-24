"""PR 184, statement L.  Own derivation from the 4x4 city matrix (nothing imported from the checked folder).
1. exact: P(s) = (s+r) G(s) from the matrix, numerator of Re P(iw) has only positive coefficients.
2. numeric attack: random networks with arbitrary positive death rates in all four groups, full Jacobian from the matrix blocks."""
import sys
import numpy as np
import sympy as sp

al, ka, ga, dl, nu, m1, r1, p1, e1 = V = sp.symbols("al ka ga dl nu m1 r1 p1 e1", positive=True)
s, w = sp.symbols("s w")
r, rho, e, m = al + ka + r1, ga + p1, dl + e1, nu + m1
A = sp.Matrix([[-m, 0, 0, dl], [0, -r, 0, 0], [0, al, -rho, 0], [nu, ka, ga, -e]])      # without infection; J enters as (-1, 1, 0, 0)
x = ((s * sp.eye(4) - A).adjugate() * sp.Matrix([-1, 1, 0, 0]))[0] / (s * sp.eye(4) - A).det()
P = sp.cancel(-(s + r) * x)
n, d = sp.fraction(P)
W = sp.symbols("W", real=True)
nn, dd = sp.expand(n.subs(s, sp.I * W)), sp.expand(d.subs(s, sp.I * W))
c = lambda q: sp.expand(q.subs(sp.I, -sp.I))
num = sp.Poly(sp.expand((nn * c(dd) + c(nn) * dd) / 2), W)
print("Re P(iw) * |denominator|^2, exact:")
for (k,), q in sorted(num.terms()):
    t = sp.Poly(q, *V).terms()
    print("  w^%d: %d terms, negative %d" % (k, len(t), sum(bool(v.is_negative) for _, v in t)))
print("P -> %s at infinity; poles: denominator =" % sp.limit(P.subs({v: 1 for v in V}), s, sp.oo), sp.factor(d))

rng = np.random.default_rng(184)
top, cnt = -9, 0
for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 6000):
    k = int(rng.integers(1, 9))
    q = np.exp(rng.uniform(-4, 4, (9, k)))
    q[rng.integers(0, 5), :] *= rng.choice([1e-9, 1], k)
    a_, k_, g_, d_, n_, m1_, r1_, p1_, e1_ = q
    r_, rh, e_, m_ = a_ + k_ + r1_, g_ + p1_, d_ + e1_, n_ + m1_
    WA, WI = np.exp(rng.uniform(-3, 3, (2, k, k))) * (rng.random((2, k, k)) < .4)
    WI += np.roll(np.diag(np.exp(rng.uniform(-3, 3, k))), 1, 0)
    if rng.random() < .5:
        WA *= 0
    X = 1 / (m_ - d_ * n_ / e_)                   # immigration 1, x without infection
    K = X[:, None] * (WA / r_ + WI * a_ / (r_ * rh))
    R0 = 1 + np.exp(rng.uniform(-3, 5))
    f = R0 / abs(np.linalg.eigvals(K)).max()
    WA, WI, K = WA * f, WI * f, K * f
    G0 = (e_ * r_ * rh - d_ * (k_ * rh + a_ * g_)) / (r_ * rh * (m_ * e_ - d_ * n_))
    F = np.ones(k)
    M = WA / r_ + WI * a_ / (r_ * rh)
    for _ in range(20000):
        N = M @ (X * F / (1 + G0 * F))
        if abs(N / F - 1).max() < 1e-14:
            break
        F = N
    if abs(N / F - 1).max() > 1e-10:
        continue
    x_ = X / (1 + G0 * F)
    D, Z = np.diag, np.zeros((k, k))
    J = np.block([[-D(m_ + F), -x_[:, None] * WA, -x_[:, None] * WI, D(d_)], [D(F), x_[:, None] * WA - D(r_), x_[:, None] * WI, Z],
                  [Z, D(a_), -D(rh), Z], [D(n_), D(k_), D(g_), -D(e_)]])
    v = np.linalg.eigvals(J)
    top = max(top, (v.real / abs(v)).max())
    cnt += 1
print("networks %d, largest Re/|.| of an eigenvalue %.4f" % (cnt, top))
