"""Positive controls: known results, a second integrator, one city against the network kernel."""
import numpy as np
from scipy.integrate import solve_ivp
from model import *

print("1. Katriel 2013 (arXiv 1307.5050, Fig. 1): SIR, R0 = 19.97, 2 weeks, births 4 % a year")
print("   expected: 0.1 yearly; 0.21, 0.3, 0.45 two years; 0.6 four years; 0.7 chaotic")
g, mu = 365 / 14, 0.04
R = 20 * g / (g + mu)
for e in (0.1, 0.21, 0.3, 0.45, 0.6, 0.68, 0.7, 0.72, 0.75):
    S = starts(24, 1)
    S[0] = equilibrium(R, g, 0.0, 0, mu)
    n = steps(R, g, e)
    o = many(S, np.tile([R, g, 0.0, e, 0.0, mu], (24, 1)), np.full(24, n), 4000, 1e-6)
    ks, c = np.unique(o[:, 0].astype(int), return_counts=True)
    L = lyapunov(o[0, 4], o[0, 5], R, g, 0.0, e, 0.0, mu, n, 2000)
    print(f"   eps={e}: periods found (0 = none up to {KMAX}) {dict(zip(ks.tolist(), c.tolist()))}, "
          f"Lyapunov exponent {L:+.3f} a year")

print("   chaos further up: largest Lyapunov exponent for eps = 0.76 ... 1.00, step 0.02")
from joblib import Parallel, delayed


def lya(e):
    n = steps(R, g, e)
    y, z = equilibrium(R, g, 0.0, 0, mu)
    for _ in range(1000):
        y, z = year(y, z, R, g, 0.0, e, 0.0, mu, n)[:2]
    return lyapunov(y, z, R, g, 0.0, e, 0.0, mu, n, 1000)


L = Parallel(4)(delayed(lya)(e) for e in np.arange(0.76, 1.001, 0.02))
print("   " + " ".join(f"{l:+.2f}" for l in L))

print("2. No season (eps = 0): every start must reach the equilibrium")
r = np.random.default_rng(2)
bad = 0
for i in range(200):
    R, g, d = r.uniform(1.2, 8), 365 / r.uniform(3, 14), 1 / 10 ** r.uniform(-1, 1)
    nu = r.uniform(0, 0.9) * d * (R - 1)
    y0, z0 = equilibrium(R, g, d, nu)
    o = many(starts(4, i), np.tile([R, g, d, 0.0, nu, 0.0], (4, 1)), np.full(4, steps(R, g, 0)), 6000, 1e-9)
    bad += np.any(np.abs(np.log(o[:, 4] / y0)) > 1e-5) or np.any(np.abs(o[:, 5] - z0) > 1e-5)
print(f"   200 random parameter sets, 4 starts each: {bad} failures")

print("3. RK4 against DOP853 (scipy, tolerance 1e-11, in log y), 40 random cases, 20 years")
w = 0
for i in range(40):
    R, g, d, e = r.uniform(1.2, 8), 365 / r.uniform(3, 14), 1 / 10 ** r.uniform(-1, 1), r.uniform(0, .6)
    y, z = starts(1, i)[0]
    f = lambda t, s: [R * g * (1 + e * np.cos(TP * t)) * (1 - np.exp(s[0]) - s[1]) - g, g * np.exp(s[0]) - d * s[1]]
    q = solve_ivp(f, (0, 20), [np.log(y), z], method="DOP853", rtol=1e-11, atol=1e-12).y[:, -1]
    n = steps(R, g, e)
    for _ in range(20):
        y, z = year(y, z, R, g, d, e, 0.0, 0.0, n)[:2]
    w = max(w, abs(np.log(y) - q[0]), abs(z - q[1]))
print(f"   largest difference in log y or z: {w:.1e}")

print("4. Network kernel with one city against the fast kernel, and two equal cities")
w = 0
for i in range(20):
    R, g, d, e = r.uniform(1.5, 5), 365 / r.uniform(4, 14), 1 / r.uniform(.3, 2), r.uniform(0, .2)
    n = steps(R, g, e)
    y, z = starts(1, i)[0]
    a = settle(y, z, R, g, d, e, 0.0, 0.0, n, 2000, 1e-9)
    for m in (1, 2):
        o = np.ones(m)
        k, s, _ = net_settle(np.tile([y, 0, z], m), e * o, 0 * o, R * g * np.ones((m, m)) / m, np.zeros((m, m)),
                             0 * o, g * o, g * o, d * o, 0 * o, 0 * o, n, 2000, 1e-9)
        if a[0] == 1 and k == 1:
            w = max(w, abs(np.log(s[0] / a[4])), abs(s[2] - a[5]))
        elif a[0] != k:
            print("   different period", a[0], k)
print(f"   largest difference {w:.1e}")
