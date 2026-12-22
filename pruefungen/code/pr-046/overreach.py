"""Floating point search: linear instability outside / at the edge of the theorem.  Hints, except where counterexample.py confirms."""
import numpy as np
rng = np.random.default_rng(46)


def jac(b, t, rho, W, de, mu, R0):
    """one city, general stages; W = infectivity up to scale; coordinates I, z (x eliminated)."""
    n = len(b)
    out = rho + mu + t.sum(1)
    A = t.T - np.diag(out)
    unit = np.linalg.solve(-A, b)
    W = W * R0 / (W @ unit)
    x = 1 / R0
    f = (1 - x) / (unit.sum() + rho @ unit / (de + mu)) / x
    M = np.zeros((n + 1, n + 1))
    M[:n, :n] = A + np.outer(b, x * W)
    M[:n, :] -= f * b[:, None]
    M[n, :n] = rho; M[n, n] = -(de + mu)
    return M


g = lambda *a: np.linalg.eigvals(jac(*a)).real.max()


def chain(r, beta, de, R0):
    n = len(r)
    t = np.diag(r[:-1], 1); rho = np.zeros(n); rho[-1] = r[-1]
    b = np.zeros(n); b[0] = 1
    return g(b, t, rho, beta, de, 0., R0)


print("control, table 1:", chain(np.array([300., 1, 1]), np.array([1., 0, 0]), 1., 1.07))
print("chain: 1 short infectious stage + m late ones, whole infection = 1; longest immunity (mean) with instability")
for m in (2, 3, 4, 6, 10, 20, 40):
    best = 0
    for tau in np.geomspace(.1, 10, 81):
        for sh in (.003, .01, .03, .1, .2):
            r = np.r_[1 / sh, np.full(m, m / (1 - sh))]
            G = max(chain(r, np.eye(m + 1)[0], 1 / tau, 1 + q) for q in np.geomspace(.01, 100, 25))
            if G > 1e-7:
                best = max(best, tau)
    print(f"  m={m:2d}: {best:.3f}")
print("chain: L latent, 1 infectious, m late; whole infection = 1, longest immunity with instability")
for L, m in ((1, 2), (1, 4), (3, 3), (5, 5), (10, 10)):
    best = 0
    for tau in np.geomspace(.1, 10, 41):
        for la in (.1, .3, .5):
            for sh in (.01, .05, .15):
                r = np.r_[np.full(L, L / la), 1 / sh, np.full(m, m / (1 - sh - la))]
                G = max(chain(r, np.eye(L + m + 1)[L], 1 / tau, 1 + q) for q in np.geomspace(.01, 100, 17))
                if G > 1e-7:
                    best = max(best, tau)
    print(f"  L={L:2d} m={m:2d}: {best:.3f}")

# general two-stage model: new infections may start in either stage, transitions both ways
worst = -9; cnt = 0
for _ in range(200000):
    b = rng.random(); b = np.array([b, 1 - b])
    t = np.exp(rng.normal(size=(2, 2)) * 3) * (1 - np.eye(2)) * (rng.random((2, 2)) < .6)
    rho = np.exp(rng.normal(size=2) * 3); W = np.exp(rng.normal(size=2) * 3) * np.array([1, rng.random() < .5])
    de = np.exp(rng.normal() * 2); G = g(b, t, rho, W, de, 0., 1 + np.exp(rng.normal() * 2.5))
    sc = max(rho.max(), de, t.max())
    worst = max(worst, G); cnt += G > 1e-7 * sc
print("general two-stage city, 200000 random cases: unstable", cnt, "largest real part", worst)
print("share of the infectious stage in the infection vs. longest immunity (infection = 1) with instability, m late stages")
for m in (2, 3, 10, 20):
    out = []
    for sh in (.01, .03, .1, .2, .3):
        r = np.r_[1 / sh, np.full(m, m / (1 - sh))]; best = 0
        for tau in np.geomspace(.03, 300, 61):
            if max(chain(r, np.eye(m + 1)[0], 1 / tau, 1 + q) for q in np.geomspace(.003, 300, 31)) > 1e-7:
                best = tau
        out.append(f"{sh}: {best:.2f}")
    print(f"  m={m:2d}  ", "  ".join(out))
