"""Attack on D >= 0 (SATZ.md, step 4): local minimisation of D/(J + A) over extreme rates and states of one city.

D is evaluated in the raw form of steps 1 to 3, before regrouping, so an error in formula (5) would show up here.
The smallest values found are evaluated again with 60 digits.   attack.py SEED [drop]   (drop: control without rho_0)
"""
import sys
import numpy as np
import mpmath
from scipy.optimize import minimize


def D(v, m=np, drop=False):
    ga, de, mu, d, a, b1, b2, q = (m.exp(t) for t in v)
    e = de + mu
    t = 1 / ((e + ga) * (1 + a))
    i0, r0 = e * t, ga * t                                          # equilibrium shares
    s0 = 1 - i0 - r0
    s, rho = 1 / (1 + b1 + b2), b1 / (1 + b1 + b2)
    i, nu0 = 1 - s - rho, mu + d * i0
    nu, J = nu0 * q, (ga + d + mu) * i0
    si, g, g0, A = s / s0, ga + d * rho, ga + d * r0, nu + de * rho
    L, dN = (ga * (nu - mu) - e * d * rho) / g, nu - mu - d * i     # S'/S, N'/N
    S = g / (ga * nu)                                               # S/Lambda
    x, y = ga * (1 - mu * S), d * (e * S - 1)
    R = 0 if x <= 0 else 1 if x >= y else x / y                     # rho_0(S)
    k0 = 0 if drop else (e + nu0 - de * i0) / e
    W = k0 * (R - r0) + nu0 * g0 / (e * d) * (1 - g * nu0 / (nu * g0))
    val = (J * m.log(si) + A * (1 / si - 1) + mu * s0 * (si - 1) - (rho - r0) * L
           - de * r0 * (1 - r0 / rho) * (g * i - (de + nu) * rho) / g + nu0 / d * (1 - 1 / q) * dN + W * L)
    return val / (J + A)


if __name__ == "__main__":
    np.seterr(all="ignore")
    rng, drop, best = np.random.default_rng(int(sys.argv[1])), sys.argv[2:] == ["drop"], []
    for _ in range(250):
        v = rng.normal(0, 3, 8)
        v[7] /= 3
        r = minimize(lambda u: float(D(np.clip(u, -14, 14), drop=drop)), v, method="Nelder-Mead", options=dict(maxiter=900, xatol=1e-9, fatol=1e-15))
        best.append(np.clip(r.x, -14, 14))
    mpmath.mp.dps = 60
    vals = sorted(D([mpmath.mpf(float(t)) for t in x], mpmath, drop) for x in best)
    print("seed", sys.argv[1], "drop" if drop else "", "250 minimisations, smallest D/(J+A), 60 digits:", mpmath.nstr(vals[0], 5), " negative:", sum(t < 0 for t in vals))
