"""Checks formula (3) of SATZ.md: V' computed from the model against the closed form, and the bound (4).
Irreducible part with an outside force h(t) that differs from its limit hinf. 60-digit arithmetic."""
import random
from mpmath import mp, mpf, log, matrix, lu_solve
mp.dps = 60
rnd = random.Random(1)
U = lambda a, b: mpf(10) ** mpf(rnd.uniform(a, b))
hf = lambda r: r - 1 - log(r)
ent = lambda r: r * log(r) - r + 1

def equilibrium(W, g, d, h):
    n = len(g); y = [mpf(1)] * n          # start above: decreases to the largest solution
    for _ in range(200000):
        F = [h[i] + sum(W[i][j] * y[j] for j in range(n)) for i in range(n)]
        new = [F[i] / (g[i] + (1 + g[i] / d[i]) * F[i]) for i in range(n)]
        if max(abs(a - b) / b for a, b in zip(new, y)) < mpf(10) ** -50: return new
        y = new
    raise ValueError

def run(kind, wrong_weights=False):
    n = rnd.randint(1, 4)
    W = [[U(-1, 1) if (rnd.random() < .5 or j == (i + 1) % n) else mpf(0) for j in range(n)] for i in range(n)]
    g = [U(-1, 1) for _ in range(n)]; d = [U(-2, 1) for _ in range(n)]
    hinf = [mpf(0)] * n
    if kind == 'inflow':
        for i in rnd.sample(range(n), rnd.randint(1, n)): hinf[i] = U(-3, 1)
    else:                                  # no limiting inflow: make R0 > 1.2 by a lower bound on row sums
        for i in range(n):
            t = sum(W[i]) / g[i]
            if t < 1.2: W[i] = [w * mpf('1.2') / t for w in W[i]]
    y = equilibrium(W, g, d, hinf); z = [g[i] * y[i] / d[i] for i in range(n)]; x = [1 - y[i] - z[i] for i in range(n)]
    M = [[x[i] * W[i][j] * y[j] for j in range(n)] for i in range(n)]; J = [g[i] * y[i] for i in range(n)]
    if kind == 'inflow':                   # c_i J_i - sum_j c_j M_ji = 1
        A = matrix(n, n); b = matrix([1] * n)
        for i in range(n):
            for j in range(n): A[i, j] = (J[i] if i == j else 0) - M[j][i]
        c = lu_solve(A, b)
    else:                                  # = 0, normalised by c_1 = 1
        A = matrix(n, n); b = matrix([0] * n)
        for i in range(n):
            for j in range(n): A[i, j] = (J[i] if i == j else 0) - M[j][i]
        for j in range(n): A[n - 1, j] = 1 if j == 0 else 0
        b[n - 1] = 1; c = lu_solve(A, b)
    c = [c[i] for i in range(n)]; assert min(c) > 0
    if wrong_weights: c = [1 / J[i] for i in range(n)]
    err = mpf(0); viol = 0
    for _ in range(40):
        h = [hinf[i] * U(-1, 1) if hinf[i] else rnd.choice([mpf(0), U(-6, 0)]) for i in range(n)]
        e = rnd.choice([0, -2, -8]); X, Y, Z = [], [], []
        for i in range(n):
            q = [U(e, 0), U(e, 0), U(e, 0)]; s = sum(q); X.append(q[0] / s); Y.append(q[1] / s); Z.append(q[2] / s)
        F = [h[i] + sum(W[i][j] * Y[j] for j in range(n)) for i in range(n)]
        dY = [X[i] * F[i] - g[i] * Y[i] for i in range(n)]; dZ = [g[i] * Y[i] - d[i] * Z[i] for i in range(n)]
        s = [X[i] / x[i] for i in range(n)]; v = [Y[i] / y[i] for i in range(n)]; w = [Z[i] / z[i] for i in range(n)]
        direct = sum(c[i] * ((1 - 1 / s[i]) * (-dY[i] - dZ[i]) + (1 - 1 / v[i]) * dY[i] + y[i] * log(w[i]) * dZ[i]) for i in range(n))
        D0 = sum(c[i] * J[i] * ((1 - x[i]) * ent(w[i]) + x[i] * ent(s[i])) for i in range(n))
        D1 = sum(c[i] * J[i] * (1 - X[i]) * hf(w[i] / s[i]) for i in range(n))
        E1 = sum(c[i] * M[i][j] * hf(s[i] * v[j] / v[i]) for i in range(n) for j in range(n) if W[i][j])
        S = sum(hf(v[i]) * (c[i] * J[i] - sum(c[j] * M[j][i] for j in range(n))) for i in range(n))
        inn = eps = mpf(0)
        for i in range(n):
            if hinf[i]:
                r = h[i] / hinf[i]; k = c[i] * x[i] * hinf[i]; inn += k * (hf(r) - hf(r * s[i] / v[i])); eps += k * hf(r)
            else: inn += c[i] * x[i] * h[i] * (1 - s[i] / v[i]); eps += c[i] * x[i] * h[i]
        closed = -D0 - D1 - E1 - S + inn
        scale = 1 + abs(direct) + D0 + D1 + E1 + abs(S) + abs(inn)
        err = max(err, abs(direct - closed) / scale); viol += direct > -D0 + eps + mpf(10) ** -30 * scale
    return err, viol

for kind in ('inflow', 'no limiting inflow'):
    r = [run(kind) for _ in range(150)]
    print(f"{kind:20s} 150 networks x 40 states: largest relative error of (3) {mp.nstr(max(a for a, _ in r), 3)}, violations of (4): {sum(b for _, b in r)}")
r = [run('no limiting inflow', True) for _ in range(150)]
print(f"control, weights 1/J*: networks with violations of (4): {sum(b > 0 for _, b in r)} of 150")
