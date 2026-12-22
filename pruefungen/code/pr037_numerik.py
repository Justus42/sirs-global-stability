"""Reviewer's spot checks for pull request 37, part A (SIRS with births and deaths). Numerics are a hint, not a proof."""
import sys, time
import numpy as np
from mpmath import mp, mpf, log, matrix, lu_solve
from scipy.integrate import solve_ivp
mp.dps = 60
rng = np.random.default_rng(37)

def draw(n, lo=-3, hi=3):
    """Rates log-uniform in [1e-3, 1e3]; W = directed ring plus random further edges; some mu exactly 0."""
    W = np.zeros((n, n))
    for i in range(n): W[i, (i + 1) % n] = 10 ** rng.uniform(lo, hi)
    M = rng.random((n, n)) < 0.3
    W[M] = 10 ** rng.uniform(lo, hi, M.sum())
    g, d, m = (10 ** rng.uniform(lo, hi, n) for _ in range(3))
    m[rng.random(n) < 0.3] = 0
    return W, g, d, m

def R0(W, g, m): return max(abs(np.linalg.eigvals(W / (g + m)[None, :])))

def equilibrium(W, g, d, m):
    """Newton in 60 digits after a monotone iteration from above, for y_i = F/(g+m + (1+g/(d+m)) F)."""
    n = len(g); W, g, d, m = [[mpf(float(v)) for v in r] for r in W], *[[mpf(float(v)) for v in a] for a in (g, d, m)]
    k = [1 + g[i] / (d[i] + m[i]) for i in range(n)]
    y = [1 / k[i] for i in range(n)]
    F = lambda y: [sum(W[i][j] * y[j] for j in range(n)) for i in range(n)]
    for _ in range(300):
        f = F(y); y = [f[i] / (g[i] + m[i] + k[i] * f[i]) for i in range(n)]
    for _ in range(60):
        f = F(y); r = matrix([(1 - k[i] * y[i]) * f[i] - (g[i] + m[i]) * y[i] for i in range(n)])
        J = matrix(n, n)
        for i in range(n):
            for j in range(n): J[i, j] = (1 - k[i] * y[i]) * W[i][j] - ((k[i] * f[i] + g[i] + m[i]) if i == j else 0)
        s = lu_solve(J, -r); y = [y[i] + s[i] for i in range(n)]
        if max(abs(s[i] / y[i]) for i in range(n)) < mpf(10) ** -45: break
    z = [g[i] * y[i] / (d[i] + m[i]) for i in range(n)]
    x = [1 - y[i] - z[i] for i in range(n)]
    assert all(v > 0 for v in x + y + z), "no positive equilibrium found"
    return W, g, d, m, x, y, z

def weights(W, X, Y):
    """c with equal row and column sums of c_i X_i W_ij Y_j; c_0 = 1."""
    n = len(X)
    if n == 1: return [mpf(1)]
    A = [[X[i] * W[i][j] * Y[j] for j in range(n)] for i in range(n)]
    M = matrix(n, n); b = matrix(n, 1)
    for i in range(n):
        for j in range(n): M[i, j] = A[j][i] - (sum(A[i]) if i == j else 0)
    for j in range(n): M[0, j] = 1 if j == 0 else 0
    b[0] = 1
    c = lu_solve(M, b); return [c[i] for i in range(n)]

G = lambda r, q: q - r - r * log(q / r)
h = lambda a: a - 1 - log(a)

def state(n):
    """Positive fractions, often extremely close to the boundary (down to 1e-12)."""
    s = []
    for _ in range(n):
        v = [mpf(10) ** mpf(float(rng.uniform(-12, 0))) if rng.random() < .5 else mpf(float(rng.uniform(.01, 1))) for _ in range(3)]
        t = sum(v); s.append([a / t for a in v])
    return [[r[k] for r in s] for k in range(3)]

def V_and_dV(p, c, s, weight=None):
    W, g, d, m, X, Y, Z = p; x, y, z = s; n = len(g)
    w = weight or (lambda i: d[i] * Y[i] / (d[i] + m[i]))
    f = [sum(W[i][j] * y[j] for j in range(n)) for i in range(n)]
    V = sum(c[i] * (G(X[i], x[i]) + G(Y[i], y[i])) + c[i] * w(i) * G(Z[i], z[i]) for i in range(n))
    dx = [m[i] * (1 - x[i]) + d[i] * z[i] - x[i] * f[i] for i in range(n)]
    dy = [x[i] * f[i] - (g[i] + m[i]) * y[i] for i in range(n)]
    dz = [g[i] * y[i] - (d[i] + m[i]) * z[i] for i in range(n)]
    parts = [c[i] * a for i in range(n) for a in ((1 - X[i] / x[i]) * dx[i], (1 - Y[i] / y[i]) * dy[i], w(i) * (1 - Z[i] / z[i]) * dz[i])]
    formula = -sum(c[i] * X[i] * W[i][j] * Y[j] * h(x[i] / X[i] * (y[j] / Y[j]) / (y[i] / Y[i])) for i in range(n) for j in range(n)) \
      - sum(c[i] * m[i] * (h(X[i] / x[i]) + X[i] * h(x[i] / X[i])) for i in range(n)) \
      - sum(c[i] * d[i] * Z[i] * ((1 - x[i]) * (h(z[i] / Z[i] / (x[i] / X[i])) + h(Z[i] / z[i])) + x[i] * h(X[i] / x[i])) for i in range(n))
    return V, sum(parts), formula, max(map(abs, parts))

t0 = time.time(); npar = nst = badV = baddV = 0; worst = mpf(0); ctl_sign = ctl_formula = ctl_c = n2 = 0
while npar < 150:
    n = int(rng.integers(1, 6)); q = draw(n)
    if R0(q[0], q[1], q[3]) <= 1.0001: continue
    p = equilibrium(*q); c = weights(p[0], p[4], p[5]); assert min(c) > 0
    npar += 1
    for _ in range(20):
        s = state(n); V, dV, fo, size = V_and_dV(p, c, s); nst += 1
        badV += V <= 0; baddV += dV >= 0; worst = max(worst, abs(dV - fo) / size)
        # positive control: weight y* instead of delta y*/(delta+mu)
        _, dV2, fo2, size2 = V_and_dV(p, c, s, lambda i: p[5][i])
        # positive control: weights c that do not balance the matrix
        if n > 1:
            _, dV3, _, _ = V_and_dV(p, [c[i] * mpf(10) ** (3 * i) for i in range(n)], s); n2 += 1; ctl_c += dV3 > 0
        ctl_formula += abs(dV2 - fo2) / size2 > mpf(10) ** -20; ctl_sign += dV2 > 0
print(f"V: {npar} parameter sets, {nst} states; V<=0: {badV}, V'>=0: {baddV}, largest relative gap formula/direct: {mp.nstr(worst,3)}")
print(f"control (wrong z weight): formula mismatch noticed in {ctl_formula}, V'>0 in {ctl_sign} of {nst}")
print(f"control (unbalanced c): V'>0 in {ctl_c} of {n2}; {time.time()-t0:.0f}s")

# threshold and local stability against the Jacobian of the full system
def jac(W, g, d, m, x, y):
    n = len(g); f = W @ y
    return np.block([[x[:, None] * W - np.diag(f + g + m), -np.diag(f)], [np.diag(g), -np.diag(d + m)]])
agree = tot = 0; row_eq = 0.
for _ in range(3000):
    n = int(rng.integers(1, 7)); W, g, d, m = draw(n, -1, 1); r = R0(W, g, m)
    if abs(r - 1) < 1e-6: continue
    s = max(np.linalg.eigvals(jac(W, g, d, m, np.ones(n), np.zeros(n))).real); tot += 1; agree += (s > 0) == (r > 1)
    row_eq = max(row_eq, abs(r - max(abs(np.linalg.eigvals(W / (g + m)[:, None])))) / r)
print(f"R0>1 <=> disease-free state linearly unstable: {agree} of {tot}; column vs row rates, largest relative gap of the radius {row_eq:.1e}")

# trajectories; starts include y tiny in one city only
def run(W, g, d, m, target, T, y0, z0):
    n = len(g)
    def f(t, u):
        y, z = u[:n], u[n:]; F = (1 - y - z) * (W @ y); return np.r_[F - (g + m) * y, g * y - (d + m) * z]
    J = lambda t, u: jac(W, g, d, m, 1 - u[:n] - u[n:], u[:n])
    o = solve_ivp(f, (0, T), np.r_[y0, z0], method="Radau", jac=J, rtol=1e-9, atol=1e-14)
    u = o.y; x = 1 - u[:n] - u[n:]
    return np.abs(u[:, -1] - target).max(), min(u.min(), x.min()), o.success
res = {"above": [], "below": [], "critical": []}; low = 0.; ok = True
for k in range(150):
    kind = ("above", "below", "critical")[k % 3]; n = int(rng.integers(1, 6)); W, g, d, m = draw(n, -1.5, 1.5)
    W *= {"above": rng.uniform(1.05, 20), "below": rng.uniform(.1, .98), "critical": 1}[kind] / R0(W, g, m)
    y0 = np.zeros(n); y0[rng.integers(n)] = 10 ** rng.uniform(-8, -.5); z0 = rng.uniform(0, 1, n) * (1 - y0)
    if kind == "above":
        p = equilibrium(W, g, d, m); y, z = (np.array([float(v) for v in a]) for a in (p[5], p[6])); x = 1 - y - z; tgt = np.r_[y, z]
    else: y = np.zeros(n); x = np.ones(n); tgt = np.zeros(2 * n)
    lam = -max(np.linalg.eigvals(jac(W, g, d, m, x, y)).real)
    T = 1e6 if kind == "critical" else 60 / lam + (60 / max(np.linalg.eigvals(jac(W, g, d, m, np.ones(n), np.zeros(n))).real) if kind == "above" else 0)
    e, l, s = run(W, g, d, m, tgt, T, y0, z0); res[kind].append(e); low = min(low, l); ok &= s
for k, v in res.items(): print(f"{k}: {len(v)} runs, largest final distance to the predicted state {max(v):.1e}")
print(f"smallest fraction seen {low:.1e}; all integrations finished: {ok}; {time.time()-t0:.0f}s")
