"""Floating-point attack on the single steps of PR 218 (hints only, own code, nothing taken from the PR).

1. boundary with left-over immunity and different rates of losing it: does variant 1 alone reach E1?
2. Theorem 3: corner inequalities of the map F and the translation fixed point <-> equilibrium
3. Theorem 4, step 1: the quadratic form for matrices that also have eigenvalues on the imaginary axis
4. Theorem 4, step 2: growth of d'Sd for two solutions near c (three cities); how large may r0 be?
5. three cities: starts next to the boundary, with empty cities and with left-over immunity
6. converse: invasion number of variant 2 below 1, start close to E1

usage: python steps.py [1..6]   (without a number: all parts in parallel)
"""
import sys
import subprocess
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import schur, solve_continuous_lyapunov, solve_sylvester

if len(sys.argv) < 2:
    jobs = [subprocess.Popen([sys.executable, __file__, str(k)], stdout=subprocess.PIPE, text=True) for k in range(1, 7)]
    out = [j.communicate()[0] for j in jobs]
    print(''.join(out), end='')
    sys.exit(any(j.returncode for j in jobs))
part = int(sys.argv[1])
rng = np.random.default_rng(218 + part)
rad = lambda A: np.abs(np.linalg.eigvals(A)).max()


def field(t, s, W, M, g, h, d, e):
    u, v, p, q = s.reshape(4, -1)
    x = 1 - u - v - p - q
    return np.r_[x * (W @ u) - g * u, x * (M @ v) - h * v, g * u - d * p, h * v - e * q]


def logfield(t, s, W, M, g, h, d, e):
    a, b, p, q = s.reshape(4, -1)
    u, v = np.exp(np.minimum(a, 1)), np.exp(np.minimum(b, 1))      # the cut only touches rejected trial steps
    x = 1 - u - v - p - q
    with np.errstate(over='ignore'):
        A = (W * np.exp(np.minimum(a[None] - a[:, None], 500))).sum(1)
        B = (M * np.exp(np.minimum(b[None] - b[:, None], 500))).sum(1)
    return np.r_[x * A - g, x * B - h, g * u - d * p, h * v - e * q]


def single(W, g, d):
    """infected fractions at the endemic equilibrium of one variant (monotone steps from above, then Newton)"""
    n, r = len(g), 1 + g / d
    y = 1 / r
    for _ in range(300):
        f = W @ y
        y = f / (g + f * r)
    for _ in range(60):
        f = W @ y
        G = (1 - r * y) * f - g * y
        y = y - np.linalg.solve((1 - r * y)[:, None] * W - np.diag(r * f + g), G)
    assert y.min() > 0 and np.abs(G).max() < 1e-13
    return y


def network(n, lo=1.2, hi=5, imm=(.5, 2)):
    g, h = rng.uniform(.5, 2, (2, n))
    d, e = g / 10 ** rng.uniform(*imm, n), h / 10 ** rng.uniform(*imm, n)
    W, M = 10 ** rng.uniform(-2, 1, (2, n, n)) * (rng.random((2, n, n)) < .7)
    for A in (W, M):                                # a ring keeps both matrices irreducible
        A[np.arange(n), (np.arange(n) + 1) % n] += .05
    W *= rng.uniform(lo, hi) / rad(W / g[:, None])
    M *= rng.uniform(lo, hi) / rad(M / h[:, None])
    return W, M, g, h, d, e


def invasion(P):
    W, M, g, h, d, e = P
    u, v = single(W, g, d), single(M, h, e)
    x1, x2 = 1 - u * (1 + g / d), 1 - v * (1 + h / e)
    return u, v, rad(x2[:, None] * W / g[:, None]), rad(x1[:, None] * M / h[:, None])


def mutual(n, **k):
    while True:
        P = network(n, **k)
        u, v, i1, i2 = invasion(P)
        if min(i1, i2) > 1.01:
            return P, u, v, i1, i2


def form(J, kap):
    """S with J'S + SJ - 2 kap S positive definite: block-diagonalise J - kap, one Lyapunov equation per block"""
    n = len(J)
    T, Q, k = schur(J - kap * np.eye(n), output='real', sort=lambda a, b=0: a > 0)
    Y = solve_sylvester(T[:k, :k], -T[k:, k:], -T[:k, k:])
    Z = Q @ np.block([[np.eye(k), Y], [np.zeros((n - k, k)), np.eye(n - k)]])
    S = np.zeros((n, n))
    S[:k, :k] = solve_continuous_lyapunov(T[:k, :k].T, np.eye(k))
    S[k:, k:] = solve_continuous_lyapunov(T[k:, k:].T, np.eye(n - k))
    Zi = np.linalg.inv(Z)
    S = Zi.T @ S @ Zi
    return (S + S.T) / 2, k


def run(P, u, v, p, q, H, m=4001):
    n = len(p)
    with np.errstate(divide='ignore'):
        a, b = np.log(u), np.log(v)
    s = np.r_[np.maximum(a, a.max() - 60), np.maximum(b, b.max() - 60), p, q]      # empty city: e^-60 of the largest
    r = solve_ivp(logfield, (0, H), s, args=P, method='LSODA', rtol=1e-9, atol=1e-11, t_eval=np.linspace(0, H, m))
    assert r.success and np.isfinite(r.y).all()
    return r.y


W = np.array([[3, 1, 1], [0, 2, 4], [3, 0, 1.]]); M = np.array([[2, 6, 0], [0, 5, 2], [1, 0, 0.]])
o = np.ones(3); D = (W, M, o, o, o / 100, o / 100)
c = np.array([4, 6, 6, 6, 4, 2]) / 1212; c = np.r_[c, 100 * c]

if part == 1:
    worst = 0
    for k in range(40):
        n = [1, 2, 3, 5][k % 4]
        W, M, g, h, d, e = P = network(n)
        y = single(W, g, d)
        q = rng.uniform(.5, .999, n)
        a = np.full(n, -80.); a[rng.integers(n)] = np.log(1e-9)
        s = solve_ivp(logfield, (0, 4000 + 60 / min(d.min(), e.min())), np.r_[a, np.full(n, -700.), 0 * q, q],
                      args=(W, 0 * M, g, h, d, e), method='LSODA', rtol=1e-10, atol=1e-12).y[:, -1]
        worst = max(worst, np.abs(np.exp(s[:n]) - y).max(), np.abs(s[2 * n:3 * n] - g * y / d).max())
    print('1. 40 networks, one variant with left-over immunity, largest distance from E1 at the end', worst)

if part == 2:
    bad, worst = 0, 0
    for k in range(200):
        n = [2, 3, 4][k % 3]
        P, u, v, i1, i2 = mutual(n)
        W, M, g, h, d, e = P
        r, s = 1 + g / d, 1 + h / e
        A, B = r[:, None] * W / g[:, None] / r, s[:, None] * M / h[:, None] / s
        F = lambda U, V: ((1 - V) * (A @ U) / (1 + A @ U), (1 - U) * (B @ V) / (1 + B @ V))
        U1, V2 = r * u, s * v
        def top(C):
            z = np.ones(n)
            for _ in range(3000): z = C @ z + z; z /= z.max()
            return z
        hh, kk = top((1 - U1)[:, None] * B), top((1 - V2)[:, None] * A)
        eps = .5 * min((i2 - 1) / (B @ hh).max(), (i1 - 1) / (A @ kk).max(), (V2 / hh).min(), (U1 / kk).min())
        a, b = F(U1, eps * hh); c, f = F(eps * kk, V2)
        bad += not ((a <= U1 + 1e-12).all() and (b >= eps * hh - 1e-12).all()
                    and (c >= eps * kk - 1e-12).all() and (f <= V2 + 1e-12).all())
        U, V = U1, eps * hh
        for _ in range(20000): U, V = F(U, V)
        z = np.r_[U / r, V / s, g / d * U / r, h / e * V / s]
        worst = max(worst, np.abs(field(0, z, *P)).max()); bad += min(z.min(), (1 - U - V).min()) <= 0
    print('2. 200 networks, violated inequalities', bad, ' largest residual of the equilibrium', worst)

if part == 3:
    low = np.inf
    for _ in range(300):
        D = np.zeros((8, 8)); D[0, 0] = .3; D[1:3, 1:3] = [[0, 2], [-2, 0]]; D[3, 3] = 0
        D[4:6, 4:6] = [[.1, 1], [-1, .1]]; D[6, 6] = -1; D[7, 7] = -.2; D[2, 3] = 1; D[1, 7] = 2
        X = rng.normal(size=(8, 8))
        if np.linalg.cond(X) > 200: continue
        J = X @ D @ np.linalg.inv(X)
        S, k = form(J, .05)
        G = J.T @ S + S @ J - .1 * S
        low = min(low, np.linalg.eigvalsh(G).min() / np.abs(G).max()); assert k == 3 and np.linalg.eigvalsh(S)[-1] > 0
    print('3. matrices with eigenvalues 0 and +-2i besides unstable ones: smallest eigenvalue of P (relative)', low)

if part == 4:
    def jac(s):                                          # the field is quadratic, central differences are exact
        return np.column_stack([(field(0, s + z, *D) - field(0, s - z, *D)) / 2 for z in np.eye(12)])


    J = jac(c); S, k = form(J, .002); G = J.T @ S + S @ J - .004 * S
    diffs = [jac(c + z) - J for z in np.eye(12)]
    r0 = np.linalg.eigvalsh(G).min() / (2 * np.linalg.norm(S, 2) * np.sqrt(sum(np.linalg.norm(E, 2)**2 for E in diffs)))
    bad = 0
    for _ in range(20000):
        a, b = (c + r0 * z / np.linalg.norm(z) * rng.random() for z in rng.normal(size=(2, 12)))
        t = a - b
        bad += 2 * t @ S @ (field(0, a, *D) - field(0, b, *D)) < .004 * t @ S @ t
    print('4. unstable dimension', k, ' an admissible r0 is', r0, ' violations of the growth inequality in 20000 pairs', bad)

if part == 5:
    z, e1 = np.zeros(3), np.eye(3)
    u1, v2 = single(W, o, o / 100), single(M, o, o / 100)
    starts = {'one case each, one city each, nobody immune': (1e-6 * e1[0], 1e-6 * e1[2], z, z),
              'variant 2 in one city only at 1e-100, E1': (u1, 1e-100 * e1[1], 100 * u1, z),
              'variant 1 in one city only at 1e-100, E2': (1e-100 * e1[1], v2, z, 100 * v2),
              '99.9 % immune after 1, both at 1e-50': (1e-50 * o, 1e-50 * o, .999 * o, z),
              'city 1 everybody infected, others empty': (.5 * e1[0], .5 * e1[0], z, z),
              'next to c': (c[:3] * 1.0001, c[3:6], c[6:9], c[9:])}
    for name, s in starts.items():
        y = np.exp(run(D, *s, 40000)[:6])[:, 3000:]
        print('5.', name, '| late min', y[:3].min().round(6), y[3:].min().round(6), '| late max - min', np.ptp(y, 1).round(4))

if part == 6:
    gone = tot = 0
    while tot < 30:
        P = network([2, 3, 4][tot % 3])
        u, v, i1, i2 = invasion(P)
        if not (i2 < .95 and i1 > 1): continue
        n = len(u); tot += 1
        y = run(P, u, 1e-6 * np.ones(n), P[2] / P[4] * u, np.zeros(n), 20000)
        gone += y[n:2 * n, -1].max() < -60
    print('6. invasion number of variant 2 below 0.95:', gone, 'of', tot, 'runs lose variant 2')
