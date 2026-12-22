"""Network SIRS model y' = x (W y) - ga y, z' = ga y - de z, x = 1 - y - z, and its linearisation at the endemic equilibrium."""
import numpy as np


def radius(P):
    """R0 = spectral radius of diag(ga)^-1 W."""
    return np.abs(np.linalg.eigvals(P["W"] / P["ga"][:, None])).max()


def growth(P):
    """r = largest real part of W - diag(ga): growth rate of a small outbreak."""
    return np.linalg.eigvals(P["W"] - np.diag(P["ga"])).real.max()


def force(P):
    """Force of infection f = W y* at the endemic equilibrium (None if R0 <= 1).

    f solves f = K (f / (1 + tau f)), K = W diag(1/ga), tau = 1/ga + 1/de. Newton from the upper side: the map is increasing
    and concave, so the iteration decreases to the positive fixed point.
    """
    if radius(P) <= 1:
        return None
    K, tau = P["W"] / P["ga"], 1 / P["ga"] + 1 / P["de"]
    f = K @ (1 / tau)
    for _ in range(500):
        g = 1 / (1 + tau * f)
        step = np.linalg.solve(np.eye(len(f)) - K * g ** 2, f - K @ (f * g))
        f = f - step
        if np.abs(step / f).max() < 1e-14:
            break
    return f


def equilibrium(P):
    f = force(P)
    x = 1 / (1 + (1 / P["ga"] + 1 / P["de"]) * f)
    return f, x, f * x / P["ga"], f * x / P["de"]


def jacobian(P):
    """Linearisation at the endemic equilibrium in the coordinates (y, z)."""
    f, x, y, z = equilibrium(P)
    F, G, D = np.diag(f), np.diag(P["ga"]), np.diag(P["de"])
    return np.block([[x[:, None] * P["W"] - G - F, -F], [G, -D]])


def rate(P):
    """a* = - spectral abscissa: slowest decay rate of small deviations."""
    return -np.linalg.eigvals(jacobian(P)).real.max()


def one_city(f, ga, de):
    """Eigenvalues for one city: l^2 + (f+de) l + f (ga+de) = 0. Returns (a, omega)."""
    disc = (f - de) ** 2 - 4 * f * ga
    if disc < 0:
        return (f + de) / 2, np.sqrt(-disc) / 2
    return 2 * f * (ga + de) / (f + de + np.sqrt(disc)), 0.0


def region_rate(f, ga, de, m=4001):
    """Smallest -Re l over the circle family (l+f+ga(1-e^{i th}))(l+de) + f ga = 0, th in [0, pi] (section 3)."""
    th = np.pi * np.linspace(0, 1, m) ** 3
    q = ga * (1 - np.exp(1j * th))
    b, c = q + f + de, de * (f + q) + f * ga
    s = np.sqrt(b * b - 4 * c)
    return -np.maximum(((-b + s) / 2).real, ((-b - s) / 2).real).max()


def random_network(rng, spread=2.0, nmax=6):
    n = rng.integers(1, nmax + 1)
    ln = lambda *size: np.exp(rng.normal(0, spread, size))
    ring = np.zeros((n, n))
    ring[np.arange(n), (np.arange(n) + 1) % n] = 1
    mask = np.maximum(ring, rng.random((n, n)) < rng.choice([0, .3, 1]))
    return dict(W=ln(n, n) * mask, ga=ln(n), de=ln(n) * rng.choice([1, .03, 30]))
