"""Independent numerical check (hint, not proof): V from its definition with adaptive quadrature, V' by differences along
trajectories, networks that mix cities with d > 0 and d = 0, large d, few infected.   numeric.py descent | ends | births SEED [N | rho0]
"""
import sys
import numpy as np
from scipy.integrate import quad, solve_ivp

rng = np.random.default_rng(int(sys.argv[2]))
MODE = sys.argv[1]
n_max = 4


def rates(n, spread, births=False):
    ln = lambda *k: np.exp(rng.normal(0, spread, k))
    P = dict(ga=ln(n), de=ln(n), mu=ln(n), d=ln(n) * rng.choice([.1, 1, 30], n), La=ln(n))
    if not births:
        P["d"][rng.random(n) < .3] = 0.
    W = ln(n, n) * (rng.random((n, n)) < .5)
    for a in range(n):                                     # a cycle makes W irreducible
        W[a, (a + 1) % n] = ln(1)[0]
    r = P["ga"] + P["d"] + P["mu"]
    W *= np.exp(rng.uniform(.05, 3)) / max(abs(np.linalg.eigvals(W / r)))      # R0 between 1.05 and 20
    P["W"] = W
    return P


def field(P, u):
    x, y, z = np.split(u, 3)
    N = x + y + z
    f = P["W"] @ (y / N)
    infl = P["b"] * N if "b" in P else P["La"]
    return np.concatenate([infl - P["mu"] * x + P["de"] * z - x * f, x * f - (P["ga"] + P["d"] + P["mu"]) * y, P["ga"] * y - (P["de"] + P["mu"]) * z])


def equilibrium(P):
    """Fixed point of step 1 from above and from below; both must agree (uniqueness)."""
    e, r = P["de"] + P["mu"], P["ga"] + P["d"] + P["mu"]
    out = []
    for start in (1., 1e-9):
        i = np.full(len(e), start)
        for _ in range(200000):
            f = P["W"] @ i
            new = f / (r + (1 + P["ga"] / e) * f)
            done = np.max(abs(new / i - 1)) < 1e-15
            i = new
            if done:
                break
        out.append(i)
    assert np.max(abs(out[0] / out[1] - 1)) < 1e-8, "two fixed points?"
    i = out[0]
    N = P["La"] / (P["mu"] + P["d"] * i)
    rho = P["ga"] * i / e
    E = np.concatenate([(1 - i - rho) * N, i * N, rho * N])
    assert np.max(abs(field(P, E)) / (np.concatenate([P["La"]] * 3))) < 1e-9
    return E


G = lambda a, c: a - c - c * np.log(a / c)


def V(P, E, c, u, drop):
    tot, n = 0., len(c)
    for k in range(n):
        ga, de, mu, d, La = (P[a][k] for a in ("ga", "de", "mu", "d", "La"))
        x, y, z = u[k::n]
        xs, ys, zs = E[k::n]
        N, Ns, e = x + y + z, xs + ys + zs, de + mu
        s, i, rho, ss, is_, rs = x / N, y / N, z / N, xs / Ns, ys / Ns, zs / Ns
        U = G(s, ss) + G(i, is_)
        if d == 0:
            tot += c[k] * (U + de * rs / ga * G(rho, rs))
            continue
        nus, S, Ss = La / Ns, N + d / ga * z, Ns + d / ga * zs
        U += quad(lambda t: (d * (t - rs) + de * rs * (1 - rs / t)) / (ga + d * t), rs, rho, epsabs=1e-13, epsrel=1e-11, limit=200)[0]
        if drop != "N":
            U += nus / d * G(N / Ns, 1)
        U += nus * (ga + d * rs) / (e * d) * G(S / Ss, 1)

        def r0(t):
            if t >= La / mu:
                return 0.
            if t <= La * (ga + d) / (d * e + ga * mu):
                return 1.
            return ga * (La - mu * t) / (d * (e * t - La))
        if drop != "rho0":
            kink = [np.log(v) for v in (La / mu, La * (ga + d) / (d * e + ga * mu)) if min(S, Ss) < v < max(S, Ss)]
            U += (1 + (nus - de * is_) / e) * quad(lambda l: rs - r0(np.exp(l)), np.log(Ss), np.log(S), points=kink or None, epsabs=1e-13, epsrel=1e-11, limit=200)[0]
        tot += c[k] * U
    return tot


def weights(P, E):
    n = len(P["ga"])
    x, y, z = np.split(E, 3)
    N = x + y + z
    B = (x / N)[:, None] * P["W"] * (y / N)
    M = np.diag(B.sum(1)) - B.T                            # M c' = 0 for balanced c B
    c = np.abs(np.linalg.svd(M)[2][-1])
    assert np.max(abs(c @ B - c * B.sum(1))) < 1e-9 * np.max(c * B.sum(1))
    return c / c.max()


def descent(drop=""):
    """drop: controls, one term of U is left out."""
    up = tests = 0
    worst = -np.inf
    for _ in range(60):
        n = rng.integers(1, n_max + 1)
        P = rates(n, 1.2)
        E = equilibrium(P)
        c = weights(P, E)
        for _ in range(12):
            u = E * np.exp(rng.normal(0, rng.choice([.3, 1.5, 3]), 3 * n))
            if rng.random() < .4:
                u[n:2 * n] *= 10. ** -rng.uniform(1, 8)
            for k in np.flatnonzero(P["d"] == 0):          # d = 0: put N at its limit, the correction term is then zero
                u[k::n] *= P["La"][k] / P["mu"][k] / u[k::n].sum()
            v = field(P, u)
            dt = 1e-5 / np.max(abs(v / u))
            rk = lambda h: u + h * field(P, u + h / 2 * v)
            a, b = V(P, E, c, rk(-dt), drop), V(P, E, c, rk(dt), drop)
            slope = (b - a) / (2 * dt) / np.max(abs(v / u))
            tests += 1
            up += slope > 1e-7 * (1 + abs(a))
            worst = max(worst, slope / (1 + abs(a)))
    print(f"descent{' without the term ' + drop if drop else ''}: states with V increasing {up} of {tests}, largest scaled slope {worst:.1e}")


def ends():
    far, out = 0., 0
    for _ in range(60):
        n = rng.integers(1, n_max + 1)
        P = rates(n, 1.)
        E = equilibrium(P)
        u = E * np.exp(rng.normal(0, 2, 3 * n))
        k = rng.integers(n)                                # one infected city, few infected, nobody immune, no susceptibles in one city
        u[n:] = 0.
        u[n + k] = 1e-6 * u[k]
        u[rng.integers(n)] *= 0
        if (u.reshape(3, n).sum(0) == 0).any():
            u[:n] = np.maximum(u[:n], 1e-3)
        T = 3000 / min(P["mu"].min(), P["de"].min(), 1)
        w = solve_ivp(lambda t, q: field(P, q), (0, T), u, method="LSODA", rtol=1e-10, atol=1e-14)
        err = np.max(abs(w.y[:, -1] / E - 1))
        far, out = max(far, err), out + (err > 1e-4)
    print(f"ends, R0 > 1: runs not at the equilibrium {out} of 60, largest relative distance {far:.1e}")
    big = 0.
    for k in range(40):
        n = rng.integers(1, n_max + 1)
        P = rates(n, 1.)
        r = P["ga"] + P["d"] + P["mu"]
        P["W"] *= rng.choice([.5, .9, .99]) / max(abs(np.linalg.eigvals(P["W"] / r)))
        u = np.exp(rng.normal(0, 2, 3 * n))
        w = solve_ivp(lambda t, q: field(P, q), (0, 5000 / min(P["mu"].min(), P["de"].min(), 1)), u, method="LSODA", rtol=1e-10, atol=1e-14)
        big = max(big, np.max(abs(w.y[:, -1] - np.concatenate([P["La"] / P["mu"], np.zeros(2 * n)]))))
    print(f"ends, R0 < 1: largest distance from (La/mu, 0, 0) {big:.1e}")


def births():
    """Shares in the model with births: end points inside and outside the condition of section 6."""
    count, far, neg = [0, 0], [0., 0.], 0
    for trial in range(80):
        n = rng.integers(1, n_max + 1)
        P = rates(n, 1., births=True)
        if trial % 2:                                      # few recoveries, many deaths: d i* close to b + delta
            P["ga"] *= .1
            P["d"] *= 10
        P["b"] = np.exp(rng.normal(-1, 1., n))
        P["mu"] = P["b"].copy()                            # mu cancels in the shares
        r = P["ga"] + P["d"] + P["b"]
        P["W"] *= np.exp(rng.uniform(.1, 3)) / max(abs(np.linalg.eigvals(P["W"] / r)))

        def shares(t, q):                                  # (i, rho) only, s = 1 - i - rho keeps the sum exact
            i, rho = np.split(q, 2)
            f = P["W"] @ i
            g = P["d"] * i - P["b"]
            return np.concatenate([(1 - i - rho) * f - r * i + P["d"] * i * i, P["ga"] * i - P["de"] * rho + g * rho])
        T = 2000 / min(P["b"].min(), P["de"].min(), 1)
        ends_ = []
        for _ in range(3):
            q = np.exp(rng.normal(0, 2, 3 * n))
            q[n:2 * n] *= 10. ** -rng.uniform(0, 6)
            q /= np.tile(q.reshape(3, n).sum(0), 3)
            ends_.append(solve_ivp(shares, (0, T), q[n:], method="LSODA", rtol=1e-10, atol=1e-14).y[:, -1])
        i = ends_[0][:n]
        if i.min() < 1e-8:
            continue
        inside = np.all(P["d"] * i <= P["b"] + np.minimum(P["b"], P["de"] * (1 - i)))
        neg += inside and np.any(P["d"] * i > P["b"])
        k = 0 if inside else 1
        count[k] += 1
        far[k] = max(far[k], max(np.max(abs(a - ends_[0])) for a in ends_))
    print(f"births: condition holds in {count[0]} networks ({neg} with d i* > b somewhere), spread of the ends {far[0]:.1e}; fails in {count[1]}, spread {far[1]:.1e}")


if MODE == "descent":
    descent(sys.argv[3] if len(sys.argv) > 3 else "")
else:
    globals()[MODE]()
