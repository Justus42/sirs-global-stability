"""Raw model with births on networks that mix rows: eigenvalues at the endemic equilibrium and long runs from extreme starts.
Control: a chain of three stages (rates 300, 1, 1, only the first infectious, de = 1), known to be unstable."""
import sys
import time
import warnings
import numpy as np
from scipy.integrate import solve_ivp
from certificate_rows import row, old

warnings.filterwarnings("ignore")                    # overflow in rejected trial steps
rng = np.random.default_rng(int(sys.argv[1]))
number = int(sys.argv[2])


def draw(kind):
    while True:
        r = np.exp(rng.uniform(-2.5, 2.5, 6))
        r[1] *= rng.random() > 0.3
        r[5] *= rng.random() * (rng.random() > 0.5)
        if kind == "I":
            r[3] = r[1] * rng.random()
        if kind == "b" and rng.random() < 0.6:
            r[3] = max(rng.choice([5 / 6, 0.5]) * r[4] * (1 + 1e-9) - r[5], r[1])
        a, b = row(*r)
        if (kind in ("I", "II") and old(*r) == kind) or (kind == "a" and a) or (kind == "b" and b):
            return r


def net():
    n = rng.integers(2, 6)
    kinds = ["a", "b"] + list(rng.choice(["a", "b", "I", "II"], n - 2))
    al, ka, ga, nu, de, mu = np.array([draw(k) for k in kinds]).T
    shape = rng.integers(3)
    mask = np.ones((n, n)) if shape == 0 else np.roll(np.eye(n), 1, axis=1) if shape == 1 else (np.roll(np.eye(n), 1, axis=1) + np.eye(n) > 0) * 1.0
    BA, BI = (rng.exponential(1, (n, n)) ** 3 * mask for _ in range(2))
    BA = BA * (rng.random(n) < 0.5)
    BI = BI + 1e-6 * mask
    r, g, A = al + ka + mu, ga + mu, nu + mu + de
    X = (mu + de) / A
    NG = X[:, None] * (BA / r + BI * al / (r * g))
    R0 = np.exp(rng.choice([rng.uniform(0.01, 0.1), rng.uniform(0.1, 2), rng.uniform(2, 6)]))
    q = R0 / abs(np.linalg.eigvals(NG)).max()
    return n, al, r, g, nu, de, mu, X, A, BA * q, BI * q, NG * q, R0


def equilibrium(n, al, r, g, nu, de, mu, X, A, BA, BI, NG, R0):
    T = (1 + de * (1 / r + al / (r * g))) / (A * X)                # S = X (1 - T J)
    J = 1 / T
    for _ in range(200000):
        F = NG @ J
        new = F / (1 + T * F)
        if abs(new / J - 1).max() < 1e-13:
            break
        J = new
    return np.r_[X * (1 - T * J), J / r, J / r * al / g]


runs, worst, far, skipped, low, retry, failed = 0, -np.inf, 0, 0, 0.0, 0, 0
while runs + skipped + failed < number:
    p = net()
    n, al, r, g, nu, de, mu, X, A, BA, BI, NG, R0 = p
    eq = equilibrium(*p)
    S, a, y = eq.reshape(3, n)
    f = BA @ a + BI @ y
    I, d = np.eye(n), np.diag
    Jac = np.block([[-d(A + f), -d(de) - S[:, None] * BA, -d(de) - S[:, None] * BI],
                    [d(f), S[:, None] * BA - d(r), S[:, None] * BI], [0 * I, d(al), -d(g)]])
    ab = np.linalg.eigvals(Jac).real.max()
    worst = max(worst, ab / min(g.min(), A.min(), r.min()))
    kind = rng.integers(4)
    z = np.zeros((3, n))
    if kind == 0:                                    # almost nobody infected, one city only
        z[0] = X
        z[1, rng.integers(n)] = 1e-10
    elif kind == 1:                                  # no susceptibles, no immune
        z[1] = rng.random(n)
        z[2] = 1 - z[1]
    elif kind == 2:                                  # everybody immune
        z[1, 0] = 1e-8
    else:
        z = rng.dirichlet(np.ones(4), n).T[:3]

    # infected in logarithms: with linear variables 11 of 1,078 runs fell below the solver tolerance (1e-14) and died out numerically
    z[1:] = np.maximum(z[1:], 1e-30)

    def rhs(t, w):
        S, a, y = w[:n], np.exp(np.minimum(w[n:2 * n], 5)), np.exp(np.minimum(w[2 * n:], 5))
        f = BA @ a + BI @ y
        return np.r_[mu * (1 - S) - nu * S + de * (1 - S - a - y) - S * f, S * f / a - r, al * a / y - g]

    def jac(t, w):
        S, a, y = w[:n], np.exp(np.minimum(w[n:2 * n], 5)), np.exp(np.minimum(w[2 * n:], 5))
        f = BA @ a + BI @ y
        SBA, SBI = S[:, None] * BA * a, S[:, None] * BI * y
        return np.block([[-d(A + f), -d(de * a) - SBA, -d(de * y) - SBI],
                         [d(f / a), SBA / a[:, None] - d(S * f / a), SBI / a[:, None]], [0 * I, d(al * a / y), -d(al * a / y)]])

    if ab > -1e-7:
        skipped += 1
        continue
    s, miss = None, 9.0
    for method, tol in (("BDF", 1e-7), ("Radau", 1e-6), ("LSODA", 1e-8)):          # next solver if one fails or stalls
        stop = time.time() + 6

        def guarded(t, w):
            if time.time() > stop:
                raise TimeoutError
            return rhs(t, w)
        try:
            s = solve_ivp(guarded, (0, 400 / -ab), np.r_[z[0], np.log(z[1:]).ravel()], method=method, jac=jac, rtol=tol, atol=1e-10)
        except (TimeoutError, ValueError, np.linalg.LinAlgError):
            s = None
        if s is not None and s.status == 0:
            miss = abs(np.r_[s.y[:n, -1], np.exp(s.y[n:, -1])] / eq - 1).max()
            break
        retry += 1
    else:
        failed += 1
        print("no solver finished: R0 %.4g, start %d" % (R0, kind), [q.tolist() if hasattr(q, "tolist") else q for q in p], z.tolist(), flush=True)
        continue
    runs, low = runs + 1, min(low, s.y[n:].max(0).min())
    far += miss > 1e-4
print("%d networks, 2 to 5 cities, always (a) and (b) mixed: %d of the runs did not reach the equilibrium, %d skipped (too slow), %d solver changes, %d without result" % (runs, far, skipped, retry, failed))
print("deepest trough: the largest infected share of all cities fell to 1e%.0f" % (low / np.log(10)))
print("largest real part of an eigenvalue / slowest rate: %.2e" % worst)
R = np.array([300.0, 1, 1])
M = np.diag(-R) + np.diag(R[:-1], -1)
x = 300 / 321
J = (1 - x) / (1 / 300 + 2 + 1)
q = J / R
Jc = np.zeros((4, 4))
Jc[0, 0], Jc[0, 1:], Jc[1:, 1:] = -1 - 321 * q[0], -1.0, M
Jc[0, 1] -= 321 * x
Jc[1, 0], Jc[1, 1] = 321 * q[0], M[0, 0] + 321 * x
print("control, chain of three stages: largest real part %.4f" % np.linalg.eigvals(Jc).real.max())
rh = lambda t, z: np.r_[1 - z.sum() - 321 * z[0] * z[1], 321 * z[0] * z[1] - 300 * z[1], 300 * z[1] - z[2], z[2] - z[3]]
s = solve_ivp(rh, (0, 1500), np.r_[x, q] * [1.001, 1, 1, 1], method="BDF", rtol=1e-8, atol=1e-13, max_step=0.5, t_eval=np.linspace(1450, 1500, 2000))
print("control, late range of the susceptible share: %.3f to %.3f, equilibrium %.3f" % (s.y[0].min(), s.y[0].max(), x))
