"""The limit model eps -> 0 of section 3 as a ring of 200 pairs: wave by shooting, and its Floquet multipliers.

V_j' = m (1 - V_j/phi_j), phi_j = V_{j-1} R_{j-1};  R_j' = c (1 - V_j R_j).  Not stiff, classical RK4 in long double.
"""
import numpy as np

from common import BUILD

LD = np.longdouble
n, m, c = 200, LD(399) / 10, LD(5694) / 10000


def rhs(X, D):
    V, R = X
    dV, dR = D
    p = np.roll(V * R, 1, axis=0)
    f = np.array([m * (1 - V / p), c * (1 - V * R)])
    p, V1, R1 = (x.astype(float)[:, None] for x in (p, V, R))
    dp = np.roll(dV * R1 + V1 * dR, 1, axis=0)
    g = np.array([-float(m) * (dV / p - V1 * dp / p**2), -float(c) * (dV * R1 + V1 * dR)])
    return f, g


def flow(X, tau, steps):
    D = np.eye(2 * n).reshape(2, n, 2 * n)
    h = tau / steps
    for _ in range(steps):
        k1, d1 = rhs(X, D)
        k2, d2 = rhs(X + h / 2 * k1, D + float(h / 2) * d1)
        k3, d3 = rhs(X + h / 2 * k2, D + float(h / 2) * d2)
        k4, d4 = rhs(X + h * k3, D + float(h) * d3)
        X = X + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        D = D + float(h / 6) * (d1 + 2 * d2 + 2 * d3 + d4)
    return X, D


w = np.loadtxt(f"{BUILD}/wave_start.txt").reshape(400, 6)
X = np.array([w[::2, 1], w[::2, 3]]).astype(LD)
X[1] = 1 + (X[1] - 1) * float(c) / 0.18150461641077545  # only a better first guess
tau = LD(1) / n
S = np.roll(np.eye(2 * n).reshape(2, n, 2 * n), 1, axis=1).reshape(2 * n, 2 * n)
for steps in (40, 80):
    for it in range(30):
        Y, D = flow(X, tau, steps)
        G = (Y - np.roll(X, 1, axis=1)).ravel()
        A = np.zeros((2 * n + 1, 2 * n + 1))
        A[:-1, :-1] = D.reshape(2 * n, 2 * n) - S
        A[:-1, -1] = rhs(Y, np.zeros((2, n, 1)))[0].ravel().astype(float)
        A[-1, n // 2] = 1
        g = abs(G).max()
        d = np.linalg.solve(A, np.append((G / g).astype(float), 0)) * g
        lam = min(LD(1), LD(0.3) / max(abs(d[:-1] / X.ravel()).max(), LD(1e-30)))
        X = X - lam * d[:-1].reshape(2, n)
        tau -= lam * d[-1]
        if abs(d).max() < 1e-16:
            break
    ev = np.linalg.eigvals(S.T @ D.reshape(2 * n, 2 * n))
    ev = ev[np.argsort(-abs(ev))] ** n
    phi = X[0] * X[1]
    print(f"steps {steps}: residual {float(g):.1e}, last step {float(abs(d).max()):.1e}, period "
          f"{np.format_float_positional(n * tau, precision=15)}, ln phi {float(np.log(phi.min())):.5f} .. {float(np.log(phi.max())):.5f}")
    print("   largest multipliers over one period:", *(f"{v.real:+.6f}{v.imag:+.6f}i (|mu| {abs(v):.6f})" for v in ev[:5]), flush=True)
# dense samples of pair 0 over one period: pair j at time i tau/8 is pair 0 at time (i/8 - j) tau
Z = np.zeros((2, 8 * n), LD)
Y = X
for i in range(8):
    Z[:, (i - 8 * np.arange(n)) % (8 * n)] = Y
    Y, _ = flow(Y, tau / 8, 20)
np.savez(f"{BUILD}/limit_ring.npz", V=Z[0], R=Z[1], T=n * tau)
