"""The same susceptibility and F as in conjecture.py, booster rate nu = 1/10 and nu = 0 (no vaccination at all).
Zero of Z = K2^ m^ - K1^ f^ (limit of short infection) by plain midpoint quadrature and Newton, floating point, for two grids."""
import numpy as np


def Z(z, nu, h, F=10., A=8.):
    a = (np.arange(int(round(A / h))) + .5) * h
    s = np.where(a < 1, .2, np.where(a < 2.1, .25, 1.))
    m = np.exp(-nu * a - F * (np.cumsum(s) - s / 2) * h); f = s * m
    W, w, g, half = np.empty(len(a), complex), 0, np.exp(-z * h), np.exp(-z * h / 2)
    for i, x in enumerate(s):                                  # W' = sigma - z W
        W[i] = w * half + x * h / 2; w = w * g + x * h
    e = np.exp(-z * a)
    return (f * W).sum() * (m * e).sum() - (m * W).sum() * (f * e).sum(), m.sum() / f.sum()


print(__doc__)
for nu in (.1, 0.):
    for h in (1e-3, 2e-4):
        z, d = .016 + 6.12j, 1e-5
        for _ in range(6):
            z -= Z(z, nu, h)[0] * 2 * d / (Z(z + d, nu, h)[0] - Z(z - d, nu, h)[0])
        print(f"nu={nu}: grid {h:g}: zero {z:.6f}, R0 {Z(z, nu, h)[1]:.4f}")
