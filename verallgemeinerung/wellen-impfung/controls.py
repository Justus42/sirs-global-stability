"""Positive controls: known values must come out before anything new is read."""
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import expm
from model import *

# 1. fixed duration: threshold gamma T = 4.6033..., Erlang m: Theta_3 = 324 etc.
def min_re(G, k):
    w = np.linspace(1e-4, 60 / G, 200001)
    return (1 + surv(1j * w, G, k).real).min()
print("thresholds of gamma*T (repo: inf 4.6033, m=3 324, m=4 75.9, m=10 12.6)")
for k, hi in [(np.inf, 50), (3, 2000), (4, 500), (10, 100)]:
    print("  k =", k, round(brentq(lambda G: min_re(G, k), 1, hi, xtol=1e-6), 4))

# 2. winding count against eigenvalues of the ODE (independent: Jacobian of the
#    chain model S, I, R1..Rm, V1..Vn, vaccination type A), random integer shapes
def jac(R0, G, m, p, Gv, n):
    y = force(R0, G, p, Gv); x = 1 / R0
    N = 2 + m + n; J = np.zeros((N, N)); r = m / G; s = n / Gv if n else 0
    iS, iI, iR, iV = 0, 1, 2, 2 + m
    J[iS, iS] -= y + p; J[iS, iI] -= R0 * x
    J[iI, iS] += y; J[iI, iI] += R0 * x - 1
    J[iR, iI] += 1
    for j in range(m):
        J[iR + j, iR + j] -= r
        J[iR + j + 1 if j < m - 1 else iS, iR + j] += r
    J[iV, iS] += p
    for j in range(n):
        J[iV + j, iV + j] -= s
        J[iV + j + 1 if j < n - 1 else iS, iV + j] += s
    return J
rng = np.random.default_rng(1)
bad = tot = unst = 0
while tot < 4000:
    m, n = rng.integers(1, 40, 2); G = 10**rng.uniform(.3, 2.9); Gv = G * 10**rng.uniform(-1, 1)
    p = 10**rng.uniform(-2, 1.5) / Gv; R0 = 1 + p * Gv + 10**rng.uniform(-2, 1.5)
    ev = np.linalg.eigvals(jac(R0, G, m, p, Gv, n)).real
    ev = np.delete(ev, np.argmin(abs(ev)))          # conserved population
    if abs(ev).min() < 1e-6: continue
    a, b = (ev > 0).sum(), unstable(R0, G, m, p, Gv, n)
    tot += 1; unst += a > 0; bad += a != b
print(f"winding count vs ODE eigenvalues: {tot} random cases, {unst} unstable, {bad} disagreements")

# 3. type B and networks against the Jacobian of the chain ODE (finite-dimensional, own code path)
from theorem_check import unstable_net, equilibrium
def num_jac(f, u):
    n = len(u); J = np.zeros((n, n))
    for j in range(n):                       # right-hand sides are quadratic: exact
        e = np.zeros(n); e[j] = 1; J[:, j] = (f(u + e) - f(u - e)) / 2
    return J
def count(J, conserved):
    ev = np.linalg.eigvals(J); ev = ev[np.argsort(abs(ev))][conserved:]
    return None if abs(ev.real).min() < 1e-6 else int((ev.real > 0).sum())
def rhs_B(u, R0, G, m, p):
    s, i, r = u[0], u[1], u[2:]; q = m / G; d = np.empty_like(u)
    d[0] = -R0 * s * i - p * s + q * r[-1]; d[1] = R0 * s * i - i
    d[2:] = -(q + p) * r; d[3:] += q * r[:-1]; d[2] += i + p * (s + r.sum())
    return d
tot = bad = unst = 0
while tot < 1500:
    m = int(rng.integers(1, 40)); G = 10**rng.uniform(.5, 2.9); p = 10**rng.uniform(-2, .7) / G
    R0 = 1 / (1 - p * surv(np.array([p + 0j]), G, m)[0].real) + 10**rng.uniform(-2, 1.2)
    y = force_B(R0, G, m, p) / R0; q = m / G; a = q / (q + p)
    r = np.zeros(m); r[0] = (y + p * (1 - y)) / (q + p)
    for j in range(1, m): r[j] = a * r[j - 1]
    u = np.r_[1 / R0, y, r]; assert abs(rhs_B(u, R0, G, m, p)).max() < 1e-9
    c = count(num_jac(lambda v: rhs_B(v, R0, G, m, p), u), 1)
    if c is None: continue
    b = unstable_B(R0, G, m, p); tot += 1; unst += b > 0; bad += b != c
print(f"type B vs ODE eigenvalues: {tot} random cases, {unst} unstable, {bad} disagreements")
def rhs_net(u, W, p, G, m, Gv, mv):
    n = len(p); U = u.reshape(n, -1); D = np.zeros_like(U); f = W @ U[:, 1]
    for i in range(n):
        s, y, r, v = U[i, 0], U[i, 1], U[i, 2:2 + m], U[i, 2 + m:]; q, w = m / G[i], mv / Gv[i]
        D[i, 0] = -s * f[i] - p[i] * s + q * r[-1] + w * v[-1]; D[i, 1] = s * f[i] - y
        D[i, 2:2 + m] = -q * r; D[i, 3:2 + m] += q * r[:-1]; D[i, 2] += y
        D[i, 2 + m:] = -w * v; D[i, 3 + m:] += w * v[:-1]; D[i, 2 + m] += p[i] * s
    return D.ravel()
tot = bad = unst = 0
while tot < 300:
    m, mv = map(int, rng.integers(3, 30, 2)); G = 10**rng.uniform(1.3, 2.7) * np.array([1, 10**rng.uniform(-.3, .3)]); Gv = G * 10**rng.uniform(-.5, .5)
    p = 10**rng.uniform(-2, 0, 2) / Gv; W = 10**rng.uniform(-3, .6, (2, 2)) + np.diag(rng.uniform(.5, 2, 2))
    b = unstable_net(W, p, G, np.full(2, float(m)), Gv, np.full(2, float(mv)))
    if b < 0: continue
    x, y, f = equilibrium(W, p, G, Gv)
    u = np.array([np.r_[x[i], y[i], np.full(m, y[i] * G[i] / m), np.full(mv, p[i] * x[i] * Gv[i] / mv)] for i in range(2)]).ravel()
    assert abs(rhs_net(u, W, p, G, m, Gv, mv)).max() < 1e-8
    c = count(num_jac(lambda v: rhs_net(v, W, p, G, m, Gv, mv), u), 2)
    if c is None: continue
    tot += 1; unst += b > 0; bad += b != c
print(f"two cities vs ODE eigenvalues: {tot} random cases, {unst} unstable, {bad} disagreements")
