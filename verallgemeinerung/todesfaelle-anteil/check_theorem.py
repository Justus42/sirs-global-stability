"""Floating-point check of the theorem in SATZ.md on random networks (hint, not a proof).

check_theorem.py [VARIANT]   V' = grad V . rhs on 400 networks with 1 to 5 cities, 3000 states each, a third of them
                             with y near 0.  Reports networks with V' > 0 and the error of formula (7).
      VARIANT = ok (default) | no_rho0 | no_S | no_N | no_rho      controls: one term of U is left out
check_theorem.py sim         60 trajectories from states with few infected: V (with its integral by quadrature) must
                             decrease and the end must be the equilibrium.  Also R0 < 1: infection must vanish.
"""
import sys
import numpy as np

KEYS = "ga de mu d L".split()


def network(rng, spread=1.7, nmax=5):
    n = rng.integers(1, nmax + 1)
    ln = lambda *s: np.exp(rng.normal(0, spread, s))
    ring = np.roll(np.eye(n), 1, 1)
    W = ln(n, n) * np.maximum(ring, rng.random((n, n)) < rng.choice([0, .3, 1]))
    P = dict(ga=ln(n), de=ln(n), mu=ln(n) * rng.choice([1e-2, 1]), d=ln(n) * rng.choice([1e-2, 1, 10]))
    x, y = ln(n), ln(n)
    e, r = P["de"] + P["mu"], P["ga"] + P["d"] + P["mu"]
    z = P["ga"] * y / e
    N = x + y + z
    P["L"] = P["mu"] * N + P["d"] * y
    P["W"] = W * (r * y / x / (W @ (y / N)))[:, None]     # equilibrium prescribed
    return P, (x, y, z)


def rhs(P, x, y, z):
    N = x + y + z
    J = x * ((y / N) @ P["W"].T)
    return P["L"] - P["mu"] * x + P["de"] * z - J, J - (P["ga"] + P["d"] + P["mu"]) * y, P["ga"] * y - (P["de"] + P["mu"]) * z


def weights(P, eq):
    x, y, z = eq
    N = x + y + z
    B = (x / N)[:, None] * P["W"] * (y / N)[None, :]
    n, row = len(B), B.sum(1)                              # stationary vector, elimination without subtraction
    A = B / row[:, None]
    for k in range(n - 1, 0, -1):
        A[:k, k] /= A[k, :k].sum()
        A[:k, :k] += np.outer(A[:k, k], A[k, :k])
    c = np.ones(n)
    for k in range(1, n):
        c[k] = c[:k] @ A[:k, k]
    c /= row                                               # diag(c) B has equal row and column sums
    return c / c.max(), B


def rho0(P, S):
    ga, de, mu, d, L = (P[k] for k in KEYS)
    a, b = ga * (L - mu * S), d * ((de + mu) * S - L)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(a <= 0, 0., np.where(a >= b, 1., a / b))


def gradient(P, eq, X, variant="ok"):
    """dU/dx, dU/dy, dU/dz per city, from the definition (4)."""
    ga, de, mu, d, L = (P[k] for k in KEYS)
    e = de + mu
    N, Ns = sum(X), sum(eq)
    s, i, rho = (a / N for a in X)
    ss, is_, rs = (a / Ns for a in eq)
    S, Ss = N + d / ga * X[2], Ns + d / ga * eq[2]
    g, gs, nus = ga + d * rho, ga + d * rs, L / Ns
    k0 = (e + nus - de * is_) / e
    a_s, a_i = 1 - ss / s, 1 - is_ / i
    a_r = (d * (rho - rs) + de * rs * (1 - rs / rho) * (variant != "no_rho")) / g
    a_N = nus / d * (1 / Ns - 1 / N) * (variant != "no_N")
    a_S = nus * gs / (e * d) * (1 / Ss - 1 / S) * (variant != "no_S") + k0 * (rs - rho0(P, S)) / S * (variant != "no_rho0")
    mean = s * a_s + i * a_i + rho * a_r
    return [(a_s - mean) / N + a_N + a_S, (a_i - mean) / N + a_N + a_S, (a_r - mean) / N + a_N + a_S * (1 + d / ga)]


def formula(P, eq, c, B, X):
    ga, de, mu, d, L = (P[k] for k in KEYS)
    e, N, Ns = de + mu, sum(X), sum(eq)
    s, i, rho = (a / N for a in X)
    ss, is_, rs = (a / Ns for a in eq)
    S, nus, q = N + d / ga * X[2], L / Ns, Ns / N
    si, w, ka = s / ss, i / is_, rho / rs
    h = lambda t: t - 1 - np.log(t)
    k0 = (e + nus - de * is_) / e
    Lg = L / S - mu - d * de / ga * X[2] / S
    D = (nus * (h(1 / si) + (1 - s) * (q - 1) * (1 / si - 1 / q)) + de * rs * (h(1 / si) + (1 - s) * (ka - 1) * (1 / si - 1 / ka))
         + mu * ss * h(si) + mu * nus * (1 - ss) / (d * is_) * (q - 1)**2 / q + k0 * Lg * (rho0(P, S) - rho))
    arcs = h(si[:, :, None] * w[:, None, :] / w[:, :, None])
    return -(c * D).sum(1) - (arcs * (c[:, None] * B)).sum((1, 2)), D


def states(rng, eq, k):
    n = len(eq[0])
    f = np.exp(rng.normal(0, 1, (3, k, n)) * rng.choice([.03, .3, 1, 3], (k, 1)))
    f[1, :k // 3] *= 10. ** -rng.uniform(1, 9, (k // 3, 1))         # y near 0 in all cities
    f[1, k // 3:k // 2] *= 10. ** -rng.uniform(0, 9, (k // 2 - k // 3, n))
    return [e * t for e, t in zip(eq, f)]


def scan(variant, nets=400, k=3000):
    rng, bad, err, dmin = np.random.default_rng(0), 0, 0., np.inf
    for _ in range(nets):
        P, eq = network(rng)
        c, B = weights(P, eq)
        X = states(rng, eq, k)
        G, R = gradient(P, eq, X, variant), rhs(P, *X)
        T = [c * a * b for a, b in zip(G, R)]
        dV, size = sum(t.sum(1) for t in T), sum(np.abs(t).sum(1) for t in T)
        bad += (dV > 1e-10 * size).any()
        if variant == "ok":
            F, D = formula(P, eq, c, B, X)
            err, dmin = max(err, (np.abs(F - dV) / size).max()), min(dmin, D.min())
    print(f"{variant}: networks with V' > 0: {bad} of {nets}" + (f", relative error of (7): {err:.1e}, smallest D: {dmin:.1e}" if variant == "ok" else ""))


def V(P, eq, c, X):
    """V from definition (4), the integral of rho_0 by Gauss-Legendre in ln S."""
    ga, de, mu, d, L = (P[k] for k in KEYS)
    e, N, Ns = de + mu, sum(X), sum(eq)
    s, i, rho = (a / N for a in X)
    ss, is_, rs = (a / Ns for a in eq)
    S, Ss = N + d / ga * X[2], Ns + d / ga * eq[2]
    g, gs, nus = ga + d * rho, ga + d * rs, L / Ns
    G = lambda a, b: a - b - b * np.log(a / b)
    t, w = np.polynomial.legendre.leggauss(400)
    l = np.log(S / Ss)
    integral = l / 2 * sum(wk * (rs - rho0(P, Ss * np.exp(l * (tk + 1) / 2))) for tk, wk in zip(t, w))
    lg = np.log(g / gs)
    A1 = rho - rs - gs / d * lg                                              # int d (r - rho*)/g
    A2 = de * rs * (lg / d - rs * (np.log(rho / rs) - lg) / ga)              # int de rho* (1 - rho*/r)/g
    U = G(s, ss) + G(i, is_) + A1 + A2 + nus / d * G(N / Ns, 1) + nus * gs / (e * d) * G(S / Ss, 1) + (e + nus - de * is_) / e * integral
    return (c * U).sum(-1), U.min()


def sim():
    from scipy.integrate import solve_ivp
    rng = np.random.default_rng(4)
    worst, up, umin = 0., 0., np.inf
    for _ in range(60):
        P, eq = network(rng, 1.)
        c, _ = weights(P, eq)
        E = np.concatenate(eq)
        n = len(eq[0])
        f = lambda t, q: np.concatenate(rhs(P, *np.split(np.exp(q), 3))) * np.exp(-q)
        q0 = np.log(E) + rng.normal(0, 1.5, 3 * n)
        q0[n:2 * n] -= rng.uniform(0, 14)
        T = 1000 / min(P["mu"].min(), P["de"].min())
        sol = solve_ivp(f, (0, T), q0, method="LSODA", rtol=1e-9, atol=1e-10)
        X = [a.T for a in np.split(np.exp(sol.y), 3)]
        v, u = V(P, eq, c, X)
        k = v[:-1] > 1e-6 * v[0]                           # below that, rounding decides
        up, umin = max(up, (np.diff(v) / v[:-1])[k].max()), min(umin, u)
        worst = max(worst, np.abs(sol.y[:, -1] - np.log(E)).max())
    print(f"R0 > 1: largest final |ln(state/equilibrium)| {worst:.1e}, largest relative increase of V {up:.1e}, smallest U {umin:.1e}")
    big = 0.
    for _ in range(40):
        P, eq = network(rng, 1.)
        r = P["ga"] + P["d"] + P["mu"]
        P["W"] *= rng.uniform(.3, .95) / np.abs(np.linalg.eigvals(P["W"] / r)).max()
        n = len(r)
        T = 400 / min(P["mu"].min(), P["de"].min())
        sol = solve_ivp(lambda t, q: np.concatenate(rhs(P, *np.split(q, 3))), (0, T), np.concatenate(eq) * np.exp(rng.normal(0, 1.5, 3 * n)), method="LSODA", rtol=1e-9, atol=1e-12)
        big = max(big, np.abs(sol.y[n:2 * n, -1]).max())
    print(f"R0 < 1: largest final number of infected {big:.1e}")


if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 else "ok"
    sim() if arg == "sim" else scan(arg)
