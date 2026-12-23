"""Simulation of the original system (1), cases of theorems 3 and 4, starts with almost nobody infected or nobody immune.
A hint, not a proof.  Control: the same test applied to a target shifted by 1 % must report failures."""
import sys, time
from collections import Counter
import numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(int(sys.argv[1])); end = time.time() + float(sys.argv[2]); C = Counter()
while time.time() < end:
    al, ka, ga, de, nu, mu = np.exp(rng.uniform(-3, 3, 6)); mu *= rng.random() < .4; ka *= rng.random() < .7
    if ka > ga: ka, ga = ga, ka
    kind = rng.integers(3)
    G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
    if kind == 0: de = 0.; mu = mu or np.exp(rng.uniform(-3, 1)); nu *= rng.random() < .7; name = 'delta = 0'
    elif kind == 1: nu = ka + (G - mu - ka) * rng.random(); name = 'kappa < nu, nu + mu < Gamma'
    else: nu = G * np.exp(rng.exponential() * 2) - mu; name = 'nu + mu >= Gamma'
    if nu < 0: continue
    q = rng.choice([0, 1, rng.random()]); R0 = 1 + np.exp(rng.uniform(np.log(.05), np.log(300)))
    r, g, A = al + ka + mu, ga + mu, mu + nu + de; X0 = (mu + de) / A; xs = X0 / R0
    bA, bI = (1 - q) * r / xs, q * r * g / (al * xs)
    as_ = A * (X0 - xs) / (r + de * (1 + al / g)); ys = al * as_ / g
    def f(t, w):
        x, a, y = w[0], np.exp(w[1]), np.exp(w[2]); J = x * (bA * a + bI * y)
        return [mu + de - A * x - de * (a + y) - J, J / a - r, al * a / y - g]
    jac = np.array([[-A - r * as_ / xs, -de - bA * xs, -de - bI * xs], [r * as_ / xs, bA * xs - r, bI * xs], [0, al, -g]])
    slow = -np.linalg.eigvals(jac).real.max()
    assert slow > 0
    st = rng.integers(3)
    s0 = [X0, np.log(1e-8), np.log(1e-9)] if st == 0 else [.02, np.log(.97), np.log(.01)] if st == 1 else [.98, np.log(.01), np.log(.01)]
    T = 25 / slow + 60 * (1 / r + 1 / g + 1 / A + 1 / (r * (R0 - 1)))
    for _ in range(3):
        o = solve_ivp(f, (0, T), s0, method='LSODA', rtol=1e-8, atol=1e-10)
        if o.status != 0: break
        w = o.y[:, -1]; d = abs(w[0] / xs - 1) + abs(np.exp(w[1]) / as_ - 1) + abs(np.exp(w[2]) / ys - 1)
        if d < 1e-3: break
        s0, T = w, 5 * T
    C[name, 'runs'] += 1; C[name, 'not at equilibrium'] += not (o.status == 0 and d < 1e-3)
    if d >= 1e-3: print('not converged', name, al, ka, ga, de, nu, mu, q, R0, st, d)
    C['control', 'runs'] += 1; C['control', 'not at equilibrium'] += abs(np.exp(w[1]) / (1.01 * as_) - 1) > 1e-3
for k in sorted(C): print(*k, C[k])
