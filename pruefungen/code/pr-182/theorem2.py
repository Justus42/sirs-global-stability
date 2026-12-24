"""PR 182, theorem 2 and formula (2).  Own code; searches for violations by local search, not only by random draws."""
import sys
import warnings
import numpy as np
from scipy.optimize import fsolve
warnings.filterwarnings('ignore')
rng = np.random.default_rng(int(sys.argv[1]) if sys.argv[0].endswith("theorem2.py") and len(sys.argv) > 1 else 0)


def spec(W, ga, de, nu):
    """equilibrium by monotone iteration on the force of infection + Newton (fsolve); full 3n linearisation in (x, y, z)."""
    n = len(ga)
    X = lambda f: 1 / (1 + nu / de + f * (1 / ga + 1 / de))
    F = lambda f: W @ (X(f) * f / ga)
    if abs(np.linalg.eigvals(W / ga * (1 / (1 + nu / de)))).max() < 1.0001:
        return None
    f = W @ np.ones(n)
    for _ in range(300):
        f = F(f)
    f = np.exp(fsolve(lambda l: np.log(F(np.exp(l))) - l, np.log(f), xtol=1e-13))
    if abs(F(f) / f - 1).max() > 1e-9:
        return None
    x = X(f)
    D = np.diag
    A = np.block([[-D(nu + f), -x[:, None] * W, D(de)], [D(f), x[:, None] * W - D(ga), 0 * W], [D(nu), D(ga), -D(de)]])
    e = np.linalg.eigvals(A)
    e = np.delete(e, np.argsort(abs(e))[:n])
    return f, e


def build(u, n, recip, nufac):
    k = n * n
    L = u[:k].reshape(n, n)
    if recip:
        C = np.exp(L + L.T)
        W = np.exp(u[k:k + n])[:, None] * C * np.exp(u[k + n:k + 2 * n])
    else:
        W = np.exp(2 * L)
    ga, de = np.exp(u[k + 2 * n:k + 3 * n]), np.exp(u[k + 3 * n:k + 4 * n] - 1.5)
    nu = nufac * ga / (1 + np.exp(-u[k + 4 * n:k + 5 * n]))
    R = np.exp(u[-1]) + 1.01
    b = 1 / (1 + nu / de)
    W = W * R / abs(np.linalg.eigvals(W / ga * b)).max()
    return W, ga, de, nu


def ratio(P, both=False):
    r = spec(*P)
    if r is None:
        return 9., 9.
    f, e = r
    W, ga, de, nu = P
    m = (de + nu).min()
    B = (f.min() + m) / 2
    o = e[abs(e.imag) > 1e-6 * abs(e)]
    a = -o.real.max() / B if len(o) else 9.
    c = -e.real.max() / min(B, m) if (4 * f * (ga + de) > (f + de + nu) ** 2).all() else 9.
    return a, c


if __name__ == "__main__":
    kind = sys.argv[2] if len(sys.argv) > 2 else "mutual"
    print("== %s: 6000 random nets with 2 to 7 cities, then local search from the 6 worst (claim: ratio rate/bound >= 1 for mutual contacts and nu <= ga)" % kind)
    recip, nf = kind != "one-way", 20 if kind == "mutual-highnu" else 1
    def get(c):
        u, n, m = c
        P = build(u, n, recip, nf)
        if m is not None:                         # some one-way roads only, plus a one-way ring
            W = P[0] * m
            W = W + W.max() * m[0, 0] * np.roll(np.eye(n), 1, 1)
            P = (W * (np.exp(u[-1]) + 1.01) / abs(np.linalg.eigvals(W / P[1] / (1 + P[3] / P[2]))).max(),) + P[1:]
        return ratio(P)
    pool = []
    for _ in range(6000):
        n = int(rng.integers(2, 8))
        c = (rng.normal(0, rng.choice([.3, 1.]), n * n + 5 * n + 1), n, None if recip else np.where(rng.random((n, n)) < .5, 1., 1e-9))
        c[0][-1] = rng.normal(1.5, 1.5)           # also strongly spreading infections, there the control finds violations
        if not recip:
            c[2][0, 0] = rng.choice([1., .1])
        pool.append((get(c), c))
    for part, nm in ((0, "swinging modes"), (1, "all modes, every city swinging alone")):
        pool.sort(key=lambda q: q[0][part])
        v = np.array([q[0][part] for q in pool])
        low = v[0]
        for r0, (u, n, m) in pool[:6]:
            best, st = r0[part], .5
            for it in range(500):
                w = u + st * rng.normal(0, 1, len(u)) * (rng.random(len(u)) < .3)
                if abs(w).max() > 6:
                    continue
                r = get((w, n, m))[part]
                if r < best:
                    best, u, st = r, w, min(st * 1.3, 1.)
                else:
                    st = max(st * .98, .005)
            low = min(low, best)
        print("%-38s nets %d, below 1: %d, smallest random %.4f, after local search %.5f" % (nm, (v < 9).sum(), (v < 1 - 1e-7).sum(), v[0], low), flush=True)
    if kind != "mutual":
        sys.exit()

    print("\n== is nu <= ga needed?  two cities, mutual contacts, simple numbers")
    best = None
    for _ in range(20000):
        a, b, c = 10 ** rng.uniform(-1, 1.5, 3)
        P = np.round([[a, b], [b, c]], 1), np.round(10 ** rng.uniform(-1, .5, 2), 1), np.round(10 ** rng.uniform(-1, .5, 2), 1), np.round(10 ** rng.uniform(-1, 1.5, 2), 1)
        if min(P[1].min(), P[2].min(), P[0].min()) <= 0 or (P[3] <= P[1]).all():
            continue
        r = ratio(P)[0]
        if best is None or r < best[0]:
            best = r, P
    if best[0] < 1:
        f, e = spec(*best[1])
        print("ratio %.4f  W=%s ga=%s de=%s nu=%s  f=%s eigenvalues %s" % (best[0], best[1][0].tolist(), *best[1][1:], np.round(f, 4), np.round(np.sort_complex(e), 4)))
    else:
        print("no violation, smallest %.4f" % best[0])

    print("\n== mutual contacts, slower than every city alone at the same f?  explicit example, every city alone swinging")
    best = None
    for start in range(25):
        u = rng.normal(0, 1, 2 * 2 + 11)
        def val(u):
            P = build(u, 2, True, 0)
            r = spec(*P)
            if r is None:
                return 9., P
            f, e = r
            W, ga, de, nu = P
            o = e[abs(e.imag) > 1e-6 * abs(e)]
            if len(o) == 0 or not (4 * f * (ga + de) > (f + de) ** 2).all():
                return 9., P
            return -o.real.max() / ((f + de).min() / 2), P
        b, P = val(u)
        for it in range(400):
            w = u + .3 * rng.normal(0, 1, len(u))
            if abs(w).max() < 4:
                c, Q = val(w)
                if c < b:
                    b, P, u = c, Q, w
        if best is None or b < best[0]:
            best = b, P
    print("ratio to slowest city %.4f with W=%s ga=%s de=%s" % (best[0], np.round(best[1][0], 4).tolist(), np.round(best[1][1], 4), np.round(best[1][2], 4)))
    P = [np.round(q, 3) for q in best[1]]
    f, e = spec(*P)
    print("rounded:", P[0].tolist(), P[1], P[2], "f", np.round(f, 4), "single-city rates", np.round((f + P[2]) / 2, 4), "eigenvalues", np.round(np.sort_complex(e), 4))

    P = np.array([[.011, 1.359], [10.266, .066]]), np.array([.615, .584]), np.array([.159, .004]), np.zeros(2)
    f, e = spec(*P)
    print("fixed example W=[[.011,1.359],[10.266,.066]] ga=(.615,.584) de=(.159,.004): f %s, single-city rates %s, both swing alone: %s, eigenvalues %s"
          % (np.round(f, 4), np.round((f + P[2]) / 2, 4), (4 * f * (P[1] + P[2]) > (f + P[2]) ** 2).tolist(), np.round(np.sort_complex(e), 4)))
    print("\n== ring of 80, ga=1, de=.01, R0=1.05")
    for nm, M in (("one-way", np.roll(np.eye(80), 1, 1)), ("mutual", (np.roll(np.eye(80), 1, 1) + np.roll(np.eye(80), -1, 1)) / 2)):
        mu = np.linalg.eigvals(M)
        f = .01 * .05 / 1.01
        r = max(np.roots([1, .01 + f + 1 - m, f * 1.01 + (1 - m) * .01]).real.max() for m in mu)
        print(nm, "%.3f" % (-r / ((f + .01) / 2)))
