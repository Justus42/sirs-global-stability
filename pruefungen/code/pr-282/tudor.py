"""Floating point check of Tudor's conjecture (1985, p. 143) for many age groups: model (2.4), eps = theta = phi = 0,
separable contacts lambda_ij = b_i a_j, only one group infectious. All N_i equal, mu_i = 0 except in the last group
(so rho_i = rho for i < n and mu_n = rho by (2.3b)). b_i = 1. Interior equilibrium: all I_i > 0, unique (monotone J).
Prints the largest real part at that equilibrium and, for one case, the range of the total infected late in a run.
"""
import numpy as np


def model(n, k, g, L):
    """n groups, group k infectious, k groups take mean time 1. L = force of infection in equilibrium."""
    rho = float(k)
    S = np.zeros(n); I = np.zeros(n); s = 1.0; i = 0.0
    for j in range(n):
        s = rho * s / (rho + L); i = (rho * i + L * s) / (rho + g)
        S[j], I[j] = s, i
    c = L / I[k - 1]                          # force = c * I_k

    def rhs(t, y):
        s, i = y[:n], y[n:]
        f = c * i[k - 1]
        sp = np.concatenate([[1.0], s[:-1]]); ip = np.concatenate([[0.0], i[:-1]])
        return np.concatenate([rho * sp - (rho + f) * s, f * s + rho * ip - (rho + g) * i])
    y = np.concatenate([S, I])
    assert abs(rhs(0, y)).max() < 1e-9
    J = np.zeros((2 * n, 2 * n))
    sh = np.diag(np.ones(n - 1), -1) * rho
    J[:n, :n] = sh - np.eye(n) * (rho + L); J[n:, n:] = sh - np.eye(n) * (rho + g)
    J[n:, :n] = np.eye(n) * L
    J[:n, n + k - 1] -= c * S; J[n:, n + k - 1] += c * S
    A = sh - np.eye(n) * (rho + g); A[:, k - 1] += c          # linearisation without infection, S = 1
    return rhs, y, np.linalg.eigvals(J), np.linalg.eigvals(A).real.max()


for n, k in [(3, 3), (5, 5), (10, 10), (20, 20), (40, 40), (80, 80)]:
    r = max(((model(n, k, g, L)[2].real.max(), g, L) for g in (2, 5, 10, 20, 40, 80, 160, 320) for L in (.1, .3, 1, 2, 4, 8)))
    print(f"n={n}: largest real part over the grid {r[0]:+.4f} at g={r[1]}, L={r[2]}")
rhs, y, ev, SA = model(40, 40, 20, 1)
print("n=40 g=20 L=1: S(A) =", round(SA, 3), " max Re =", round(ev.real.max(), 4), " min I_i =", y[40:].min())
h, x, tot = .01, y * np.r_[np.ones(40), np.full(40, 1.05)], []      # Runge-Kutta, step .01, rates up to 60
for m in range(40000):
    k1 = rhs(0, x); k2 = rhs(0, x + h / 2 * k1); k3 = rhs(0, x + h / 2 * k2); k4 = rhs(0, x + h * k3)
    x = x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    if m >= 30000:
        tot.append(x[40:].mean())
print("mean infected fraction for t in [300,400]: min %.3e max %.3e, equilibrium %.3e" % (min(tot), max(tot), y[40:].mean()))
