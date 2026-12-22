"""Direct check of V = sum_i c_i [ G(x_i;x_i*) + G(y_i;y_i*) + y_i* (z_i ln(z_i/z_i*) - z_i + z_i*) ],
G(u;v) = u - v - v ln(u/v), for any number of cities, 50 digits. V' is taken straight from the model
equations; nothing from the hand derivation is used except the weights c (balance condition).

Usage: entropy_check.py [seed]
"""
import sys

import mpmath as mp
import numpy as np

mp.mp.dps = 50
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


def system(n, sparse):
    """Random rational equilibrium and W; gamma and delta follow. Rates spread over many decades."""
    f = rng.dirichlet([.3, .3, .3], n).clip(1e-6)
    f = f / f.sum(1, keepdims=True)
    x, y, z = [[mp.mpf(float(v)) for v in f[:, k]] for k in range(3)]
    x = [1 - y[i] - z[i] for i in range(n)]
    assert min(x + y + z) > 0
    W = 10 ** rng.uniform(-3, 3, (n, n))
    if sparse:  # directed ring only
        W = W * np.roll(np.eye(n), 1, axis=1)
    W = mp.matrix(W.tolist())
    I = [sum(W[i, j] * y[j] for j in range(n)) for i in range(n)]
    g = [x[i] * I[i] / y[i] for i in range(n)]
    d = [g[i] * y[i] / z[i] for i in range(n)]
    # balance: sum_j b_ij = sum_j b_ji, b_ij = c_i x_i* W_ij y_j*
    M = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            M[i, j] = x[i] * W[i, j] * y[j]
    A = mp.matrix(n + 1, n)
    for j in range(n):
        for i in range(n):
            A[j, i] += M[i, j]
            A[j, j] -= M[j, i]
        A[n, j] = 1
    # row j: sum_i c_i M_ij - c_j sum_i M_ji = 0
    c = mp.lu_solve(A, mp.matrix([0] * n + [1]))
    assert min(c) > 0
    return W, g, d, x, y, z, list(c)


def vdot(P, y, z):
    W, g, d, xs, ys, zs, c = P
    n, x, s = len(y), None, mp.mpf(0)
    x = [1 - y[i] - z[i] for i in range(n)]
    for i in range(n):
        inf = x[i] * sum(W[i, j] * y[j] for j in range(n))
        dx, dy, dz = d[i] * z[i] - inf, inf - g[i] * y[i], g[i] * y[i] - d[i] * z[i]
        s += c[i] * ((1 - xs[i] / x[i]) * dx + (1 - ys[i] / y[i]) * dy + ys[i] * mp.log(z[i] / zs[i]) * dz)
    return s


worst, wrong, count, cmin = mp.mpf(-10) ** 9, 0, 0, 1
for k in range(400):
    n = int(rng.integers(1, 7))
    P = system(n, sparse=k % 3 == 0 and n > 1)
    cmin = min(cmin, min(P[6]))
    for m in range(60):
        kind = m % 4
        if kind == 0:
            f = rng.dirichlet([.3, .3, .3], n).clip(1e-9)
        elif kind == 1:
            f = np.array([[float(P[3][i]), float(P[4][i]), float(P[5][i])] for i in range(n)])
            f = f * np.exp(rng.normal(size=(n, 3)) * 10 ** rng.uniform(-6, 0))
        elif kind == 2:  # all cities near y = 0
            f = rng.dirichlet([1, 1, 1], n).clip(1e-9)
            f[:, 1] *= 10 ** rng.uniform(-12, -2)
        else:  # some cities near a corner
            f = rng.dirichlet([1, 1, 1], n) * 10 ** -rng.uniform(0, 10, (n, 3))
        f = f / f.sum(1, keepdims=True)
        y, z = [mp.mpf(float(v)) for v in f[:, 1]], [mp.mpf(float(v)) for v in f[:, 2]]
        if min(1 - a - b for a, b in zip(y, z)) <= 0:
            continue
        v = vdot(P, y, z)
        worst, count = max(worst, v), count + 1
        # control: unbalanced weights c must be caught
        wrong += vdot(P[:6] + ([(i + 1) ** 3 for i in range(n)],), y, z) > 0
print(f"{count} states in 400 systems with 1 to 6 cities, smallest weight c {mp.nstr(cmin, 3)}")
print("largest V' =", mp.nstr(worst, 5), "(must be negative)")
print("control, wrong weights c: V' > 0 in", wrong, "states (must be positive)")
