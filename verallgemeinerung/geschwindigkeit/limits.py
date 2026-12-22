"""Scaling laws of a*: R0 -> 1, slow waning, weakly linked cities; and why V alone gives a poor rate."""
import numpy as np
from model import *

rng = np.random.default_rng(2)


def balance(P):
    f, x, y, z = equilibrium(P)
    M = x[:, None] * P["W"] * y / (P["ga"] * y)[:, None]       # row-stochastic matrix P
    n = len(f)
    A = np.vstack([(np.eye(n) - M).T, np.ones(n)])
    B = np.linalg.lstsq(A, np.r_[np.zeros(n), 1], rcond=None)[0]
    return M, B


print("1. R0 -> 1: a*/r, r = growth rate of a small outbreak")
for k in range(3):
    n = k + 2
    W0, ga, de = np.exp(rng.normal(0, 1, (n, n))), np.exp(rng.normal(0, 1, n)), np.exp(rng.normal(0, 1, n))
    W0 = W0 / radius(dict(W=W0, ga=ga))
    print("  n =", n, " ".join(f"R0-1={e:g}: {rate(P) / growth(P):.5f}" for e in (.1, .01, .001, 1e-4) for P in [dict(W=W0 * (1 + e), ga=ga, de=de)]))

print("2. slow waning, de = eps d: predicted pair (rate, frequency) against the eigenvalues")
for k in range(5):
    n = k + 1
    W, ga, d = np.exp(rng.normal(0, 1, (n, n))), np.exp(rng.normal(0, 1, n)), np.exp(rng.normal(0, 1, n))
    W = W * 2.5 / radius(dict(W=W, ga=ga))
    for eps in (1e-3, 1e-5, 1e-7):
        P = dict(W=W, ga=ga, de=eps * d)
        M, B = balance(P)
        phi = force(P) / eps
        N = (B / ga).sum()
        Om = np.sqrt((B * phi).sum() / N)
        a = Om / ga - phi / Om
        u = np.linalg.lstsq(np.vstack([np.eye(n) - M, B]), np.r_[a, 0], rcond=None)[0]
        extra = (B * a * u).sum() / N
        pred = (((B * phi / ga).sum() / N) + (B * phi * d).sum() / (B * phi).sum() + extra) / 2
        lam = np.linalg.eigvals(jacobian(P))
        pair = lam[np.argmin(np.abs(lam - 1j * np.sqrt(eps) * Om))]
        print(f"  n={n} eps={eps:g}: -Re/eps {-pair.real / eps:.5f} (law {pred:.5f}, heterogeneity part {extra / 2:.4f})  Im/sqrt(eps) {pair.imag / eps ** .5:.5f} (law {Om:.5f})"
              f"  a*/eps {-lam.real.max() / eps:.5f}  bound {min(phi.min(), d.min()):.4f}")

print("3. weakly linked: two cities, W = [[R1, e], [e, R2]], ga = 1, de = 0.2")
tau = 1 + 1 / .2
for R1, R2 in [(3, 2), (3, .5), (3, 1.0)]:
    out = []
    for e in (1e-2, 1e-4, 1e-6, 1e-8):
        P = dict(W=np.array([[R1, e], [e, R2]]), ga=np.ones(2), de=np.full(2, .2))
        out.append(rate(P))
    single = lambda R: one_city((R - 1) / tau, 1, .2)[0] if R > 1 else min(1 - R, .2)
    print(f"  R1={R1} R2={R2}: a* = " + " ".join(f"{a:.3e}" for a in out) + f"   smaller of the two separate rates {min(single(R1), single(R2)):.3e}")
    if R2 == 1:
        y1 = (1 - 1 / R1) / tau
        print("     critical city, a*/(2 ga sqrt(tau e y1*)): " + " ".join(f"{a / (2 * np.sqrt(tau * e * y1)):.4f}" for a, e in zip(out, (1e-2, 1e-4, 1e-6, 1e-8))))

print("4. V alone gives the wrong scale: one city, ga = 1, R0 = 3; smallest -V'/V near the equilibrium against the true rate 2 a* of a squared distance")
for de in (1e-1, 1e-2, 1e-3, 1e-4):
    f, x, y, z = (q[0] for q in equilibrium(dict(W=np.array([[3.]]), ga=np.ones(1), de=np.array([de]))))
    # second-order parts of V and -V' (section 2) in (sigma, zeta), nu = -(x sigma + z zeta)/y
    l = np.array([x, z])
    H = np.diag([x, y * z]) + np.outer(l, l) / y
    Q = y * np.array([[2., -(1 - x)], [-(1 - x), 2 * (1 - x)]])
    k = np.linalg.eigvals(np.linalg.solve(H, Q)).real.min()
    print(f"  de={de:g}: V {k:.3e}, 2 ga (y*/x*)^2 = {2 * (y / x) ** 2:.3e}, 2 a* = {2 * one_city(f, 1, de)[0]:.3e}")
