"""Recomputes the table on Huang, Cooke, Castillo-Chavez (report BU-1071-M, system (3.1) and the example after Remark 2).
n = 2, A = 4, sigma = 1, theta = 1, r = 1/2, L = l_ij plus theta on the diagonal = [[1 - eps, eps/10], [1, 9/10]], mu0 = 1.
Reads: L contains the within-group part, since then G(mu0, 0) = [[-eps, eps/10], [1, -1/10]] as printed in the report."""
import sys
import numpy as np
from scipy.optimize import brentq, fsolve

A, SI, TH, R = 4.0, 1.0, 1.0, 0.5


def field(u, mu, eps):
    S, I = u[:2], u[2:]
    l = np.array([[1 - eps, eps / 10], [1.0, 0.9]])
    T = S + I
    inc = S * (TH * I / T + l @ I / (R * T.sum()))
    return np.concatenate([A - inc - mu * S, inc - mu * (SI + 1) * I])


def equilibria(mu, eps, rng, starts):
    found = []
    top = A / (mu * (SI + 1))
    for _ in range(starts):
        i0 = top * (rng.random(2) if rng.random() < 0.3 else 10 ** rng.uniform(-5, 0, 2))
        fun = lambda li: field(np.concatenate([A / mu - (SI + 1) * np.exp(li), np.exp(li)]), mu, eps)[2:] / np.exp(li)
        li, _, ok, _ = fsolve(fun, np.log(i0), full_output=True, xtol=1e-13)
        i = np.exp(li)
        if ok == 1 and np.all(i < top) and np.all(i > 1e-9) and np.max(np.abs(fun(li))) < 1e-9:
            if not any(np.allclose(i, j, rtol=1e-5) for j in found):
                found.append(i)
    out = []
    for i in found:
        u = np.concatenate([A / mu - (SI + 1) * i, i])
        J = np.array([(field(u + h, mu, eps) - field(u - h, mu, eps)) / 2e-6 for h in 1e-6 * np.eye(4)]).T
        out.append("stable" if np.linalg.eigvals(J).real.max() < 0 else "unstable")
    return sorted(out)


def slope(eps, amp=1e-4):
    """mu - 1 on the branch at small amplitude: > 0 means the branch starts below R0 = 1 (h < 0)."""
    def fun(v):
        i = amp * np.array([1.0, 10 * np.exp(v[0])])
        mu = 1 + amp * v[1]
        return field(np.concatenate([A / mu - (SI + 1) * i, i]), mu, eps)[2:] / i / amp
    return fsolve(fun, [0.0, 0.0], xtol=1e-13)[1]


rng = np.random.default_rng(1)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 150
for eps, mus in ((0.001, (0.9, 0.99, 0.999, 1.0002, 1.001, 1.003, 1.01)), (0.003, (1.0002,)), (0.01, (1.001, 1.005, 1.02))):
    for mu in mus:
        print(f"eps {eps}  mu {mu}: {equilibria(mu, eps, rng, n)}")
print("branch direction changes at eps =", round(brentq(slope, 0.004, 0.02, xtol=1e-7), 5))
