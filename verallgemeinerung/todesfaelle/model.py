"""Models of SATZ.md, random networks and equilibria.  Arrays have shape (cities,) or (states, cities).

I  numbers, constant inflow:      x' = L - mu x + de z - x W y,  y' = x W y - (ga+d+mu) y,  z' = ga y - (de+mu+eta) z
C  like I, but force of infection W (y/N)
B  shares, births b per head:     x' = b - b x + de z - x W y + d x y,  y' = x W y - (ga+d+b) y + d y^2,
                                  z' = ga y - (de+b) z + d y z,   x + y + z = 1
"""
import numpy as np


def rhs(var, P, x, y, z):
    d, ga, de = P["d"], P["ga"], P["de"]
    if var == "B":
        b, J = P["b"], x * (y @ P["W"].T)
        return b - b * x + de * z - J + d * x * y, J - (ga + d + b) * y + d * y * y, ga * y - (de + b) * z + d * y * z
    mu, J = P["mu"], x * ((y if var == "I" else y / (x + y + z)) @ P["W"].T)
    return P["L"] - mu * x + de * z - J, J - (ga + d + mu) * y, ga * y - (de + mu + P["eta"]) * z


def random_network(rng, var, spread=1.5, nmax=5, wide=False):
    """Random rates; the endemic equilibrium is prescribed and W is scaled to fit it.
    wide: d and eta (differences of death rates) may be negative, subject to condition (A) of SATZ.md."""
    n = rng.integers(1, nmax + 1)
    ln = lambda *s: np.exp(rng.normal(0, spread, s))
    ring = np.roll(np.eye(n), 1, 1)
    W = ln(n, n) * np.maximum(ring, rng.random((n, n)) < rng.choice([0, .3, 1]))
    P = dict(ga=ln(n), de=ln(n), d=ln(n) * rng.choice([.01, 1, 5]))
    if var == "B":
        P["b"] = P["d"] * (1 + ln(n) * rng.choice([0, 1]))          # condition d <= b
        while True:
            y = rng.random(n) ** rng.choice([.3, 1, 2])
            E = P["de"] + P["b"] - P["d"] * y
            z = P["ga"] * y / E
            if (y + z < 1).all():
                break
            P["ga"] = P["ga"] / 2
        x, r = 1 - y - z, P["ga"] + P["d"] + P["b"] - P["d"] * y
    else:
        P["mu"], P["eta"] = ln(n) * rng.choice([1e-3, .1, 1]), ln(n) * rng.choice([0, 1])
        for i in range(n if wide else 0):
            while True:
                ga, de, mu = P["ga"][i], P["de"][i], ln(1)[0]
                d, eta = (ln(2) * rng.choice([-.3, 1], 2)) * mu
                if min(mu + d, mu + eta, ga + d, de + eta) > 0 and min(d, eta) < 0 and (ga + d) * (de + eta) >= ga * de:
                    P["mu"][i], P["d"][i], P["eta"][i] = mu, d, eta
                    break
                P["ga"][i], P["de"][i] = ln(2)
        x, y, r = ln(n), ln(n), P["ga"] + P["d"] + P["mu"]
        z = P["ga"] * y / (P["de"] + P["mu"] + P["eta"])
        P["L"] = P["mu"] * x + r * y - P["de"] * z
        assert (P["L"] > 0).all()
    out = y if var != "C" else y / (x + y + z)
    P["W"] = W * (r * y / x / (W @ out))[:, None]
    assert max(np.abs(t).max() for t in rhs(var, P, x, y, z)) < 1e-9 * max(1, max(v.max() for v in P.values()))
    return P, (x, y, z)


def balance(beta0):
    """c > 0 such that diag(c) beta0 has equal row and column sums (stationary vector, GTH elimination without subtraction)."""
    n, row = len(beta0), beta0.sum(1)
    A = beta0 / row[:, None]
    for k in range(n - 1, 0, -1):
        A[:k, k] /= A[k, :k].sum()
        A[:k, :k] += np.outer(A[:k, k], A[k, :k])
    w = np.ones(n)
    for k in range(1, n):
        w[k] = w[:k] @ A[:k, k]
    return w / w.sum() / row * row.max()


def states(rng, eq, k):
    s = np.exp(rng.normal(0, 1, (3, k, len(eq[0]))) * rng.choice([.03, .3, 1, 3], (k, 1)))
    return [e * t for e, t in zip(eq, s)]
