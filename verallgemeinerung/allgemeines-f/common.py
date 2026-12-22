"""Model (4) of Tang, Teng, Jiang 2015, each city measured in units of b/mu_1.

x' = a(1-x) - J + dl z,  y' = J - r y,  z' = g y - d z,   J_i = f_i(x_i) sum_j W_ij g_ij(y_j),
a = mu_1, r = mu_2 + g, d = mu_3 + dl.  Hints, not proofs, unless a file says exact.
"""
import numpy as np


def rho(r, d, g, dl):
    """Smaller root of (r - s)(d - s) = g dl, written without cancellation."""
    s = r + d
    return 2 * np.maximum(r * d - g * dl, 0) / (s + np.sqrt((r - d) ** 2 + 4 * g * dl))


def rates(rng, n, kind):
    """kind: closed (nobody dies), equal (death rates), D (conditions (6) and (D)), notD ((6), (D) fails), not6 (condition (A) fails)."""
    out = []
    while len(out) < n:
        a, g, dl = 10 ** rng.uniform(-2, 2, 3)
        p = q = 0.0
        if kind == "closed":
            a = 0.0
        if kind in ("D", "notD"):
            p, q = a * 10 ** rng.uniform(-3, 3, 2) * (rng.random(2) < .8)
        if kind == "not6":
            p, q = a * (10 ** rng.uniform(-3, 1, 2) - 1)
        r, d = a + p + g, a + q + dl
        s = rho(r, d, g, dl)
        good = kind in ("equal", "closed") or (kind == "D" and s * (d - s) <= a * d) \
            or (kind == "notD" and s * (d - s) > 1.2 * a * d) or (kind == "not6" and s < .8 * a)
        if good:
            out.append((a, r, d, g, dl))
    return np.array(out).T


def equilibrium(rng, par):
    a, r, d, g, dl = par
    x = np.where(rng.random(len(a)) < .3, 10 ** rng.uniform(-3, -.5, len(a)), rng.uniform(.02, .98, len(a)))
    s = rho(r, d, g, dl)                        # r d - g dl = s (r + d - s);  a = 0: closed city, s = 0
    J = (1 - x) * np.divide(a, s, out=np.ones_like(a), where=a > 0) * r * d / (r + d - s)
    return x, J / r, g * J / (r * d), J


def network(rng, n):
    s = rng.random((n, n)) ** 3 * (rng.random((n, n)) < .6)
    for i in range(n):
        s[i, (i + 1) % n] += .1
    return s / s.sum(1, keepdims=True)


def susceptibility(rng, x):
    """Increasing f_i with f_i(0) = 0: powers, saturation, a steep step anywhere; per city."""
    n = len(x)
    kind = rng.integers(0, 3, n)
    p = 10 ** rng.uniform(-1.3, 1, n)
    c = 10 ** rng.uniform(-1, 4, n)
    m = np.where(rng.random(n) < .5, x * 10 ** rng.normal(0, .1, n), rng.random(n))
    w = m * 10 ** rng.uniform(-3, -.5, n)
    s = 10 ** rng.uniform(-2, 1, n)
    sig = lambda t: .5 * (1 + np.tanh(t))

    def f(t):
        t = np.maximum(t, 0)
        step = s * t + sig((t - m) / w) - sig(-m / w)
        return np.choose(kind, [t ** p, t / (1 + c * t), step])
    return f


def saturation(rng, y):
    """g_ij(y)/g_ij(y*) as a function of y (one curve per source city)."""
    n = len(y)
    kind = rng.integers(0, 3, n)
    c = 10 ** rng.uniform(-1, 2, n) / y
    k = y * 10 ** rng.uniform(-.5, 1, n)
    G = lambda t: np.choose(kind, [t, t / (1 + c * t), np.minimum(t, k)])
    return lambda t: G(np.maximum(t, 0)) / G(y)


def balance(share):
    """B_i with sum_i B_i share_ij = B_j."""
    w, v = np.linalg.eig(share.T)
    b = np.abs(np.real(v[:, np.argmax(w.real)]))
    return b / b.sum()
