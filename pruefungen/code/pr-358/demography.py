"""Births and deaths at one common rate mu turn zeta into min(zeta, Exp(mu)).

1. sympy: the condition-(C) function psi of the killed law, for the ordinary SIRS durations.
2. floating point: the SIRS model with infection age and demography (Chen, Yang, Zhang 2014, constant
   recovery rate) satisfies s = 1 - Pmu*j with Pmu = exp(-mu t) P(t), j new infections per head.
"""
import numpy as np
import sympy as sp

z, m, c, d = sp.symbols("z mu c d", positive=True)
psi = (c + d + z) / (c * d)                                   # (1 - f)/(z f) without demography
P = lambda s: (c + d + s) / ((c + s) * (d + s))               # Laplace transform of P(zeta > t)
Pm = P(z + m)
f = 1 - z * Pm
killed = sp.simplify((1 - f) / (z * f))
u = psi.subs(z, z + m)
print("psi_mu = psi(z+mu)/(1+mu psi(z+mu)):", sp.simplify(killed - u / (1 + m * u)) == 0)
form = 1 / m - (c * d / m**2) / (z + m + c + d + c * d / m)
print("psi_mu = 1/mu - const/(z+const):", sp.simplify(killed - form) == 0, " (derivative completely monotone)")

mu, k, de, dt, n = 0.02, 1.0, 0.1, 0.002, 30000                # mean protection 10, life 50, infection 1
a = dt * np.arange(n + 1)
prof = np.exp(-(mu + k) * a) * ((a > 0.8) & (a < 1.6))         # beta(a) = window
prof *= 3 / (prof.sum() * dt)
prof = prof[: int(1.7 / dt)]
s, i, r = 0.7, 0.3, 0.0
j = np.zeros(n + 1)
S = np.empty(n + 1)
hist = np.zeros(len(prof)); hist[0] = 0.3 / dt                 # 0.3 infected exactly at time 0
buf = np.concatenate([np.zeros(len(prof)), np.zeros(n + 1)])
buf[len(prof)] = 0.3 / dt
w = prof[::-1]
for t in range(n + 1):
    S[t] = s
    F = dt * buf[t + 1: t + 1 + len(prof)] @ w if t else 0.0
    new = s * F
    if t:
        buf[len(prof) + t] = new
    s, i, r = (s + dt * (mu - new - mu * s + de * r), i + dt * (new - (mu + k) * i), r + dt * (k * i - (mu + de) * r))
J = buf[len(prof):]
Pmu = np.exp(-mu * a) * (k * np.exp(-de * a) - de * np.exp(-k * a)) / (k - de)
err = max(abs(S[t] - (1 - dt * J[: t + 1][::-1] @ Pmu[: t + 1])) for t in range(200, n, 500))
print(f"s = 1 - Pmu*j along a run: largest difference {err:.1e} (step {dt})")
print(f"end of run: s = {S[-1]:.4f}, 1/R0 = {1/3:.4f}")
