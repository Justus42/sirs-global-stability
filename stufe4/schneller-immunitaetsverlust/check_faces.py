"""Numerical check of the key step: the largest term of V decreases at every admissible state.

This is a hint, not a proof; the proof is in lean/SIRS/FastWaning/. Needs numpy.
Terms per city: +-p, +-q/b, +-(p-q)/m with p = y/y* - 1, q = z/z* - 1.

Run A: random networks (1 to 6 cities, half of them pure one-way rings with W_ii = 0), delta only 2 %
       above the limit of the condition. Expected: no state where a largest term does not decrease.
Run B (positive control): the same with delta = 0.05 gamma, far outside the condition.
       Expected: such states are found.
"""
import numpy as np

EPS = 1e-13


def equilibrium(W, g, d):
    """Fixed point of y -> w / (g + (1 + g/d) w), w = W y; None if not converged."""
    y = np.full(len(g), 0.5)
    for _ in range(20000):
        w = W @ y
        new = w / (g + (1 + g / d) * w)
        if np.max(np.abs(new - y)) < 1e-15:
            return new, g / d * new
        y = new
    return None


def limit(g, w):
    """Smallest d with (g^2 - d^2)(w + d) <= 2 g d^2, by bisection."""
    lo, hi = np.zeros_like(g), g.copy()
    for _ in range(60):
        mid = (lo + hi) / 2
        ok = (g**2 - mid**2) * (w + mid) < 2 * g * mid**2
        lo, hi = np.where(ok, lo, mid), np.where(ok, mid, hi)
    return hi


def shape(g, d, w):
    """b, m as in `exists_shape`: 1 + eps and 1 + d/g - eps with eps small enough."""
    eps = 0.1 * np.minimum(1, d / g)
    for _ in range(40):
        b, m = 1 + eps, 1 + d / g - eps
        if np.all(g * (b + 1 - m) + w * np.maximum((1 + g / d) * b - m, 0) < d * m):
            break
        eps = eps / 2
    return b, m


def random_state(rng, ye, ze, m):
    n, kind = len(ye), rng.integers(4)
    y, z = rng.dirichlet([0.5, 0.5, 0.5], n)[:, :2].T
    if kind == 1:  # hardly any infection
        y = y * 10 ** -rng.uniform(0, 8)
    if kind == 2:  # near the equilibrium
        r = 10 ** -rng.uniform(0, 3)
        y, z = ye + (y - ye) * r, ze + (z - ze) * r
    if kind == 3:  # the critical corner p = +-a, q = -+(m - 1) a
        a, sign = rng.random(), rng.choice([-1, 1], n)
        y, z = ye * (1 + sign * a), ze * (1 - sign * a * (m - 1) * rng.uniform(0.9, 1.1, n))
        if (y + z > 1).any() or (z < 0).any():
            return None
    return np.maximum(y, 1e-14), z


def run(seed, control, networks=1500, states=200):
    rng = np.random.default_rng(seed)
    tested = bad = used = below = 0
    for _ in range(networks):
        n = rng.integers(1, 7)
        W = rng.lognormal(0, 1.2, (n, n)) * (rng.random((n, n)) < 0.4)
        if rng.random() < 0.5:
            W[:] = 0
        for i in range(n):  # the ring makes W irreducible
            W[i, (i + 1) % n] = max(W[i, (i + 1) % n], rng.lognormal())
        g = rng.lognormal(0, 0.8, n)
        W *= rng.uniform(1.1, 6) / max(abs(np.linalg.eigvals(W / g[:, None])))  # R0
        w = W.sum(1)
        d = 0.05 * g if control else 1.02 * limit(g, w)
        eq = equilibrium(W, g, d)
        if eq is None:
            continue
        ye, ze = eq
        b, m = shape(g, d, w)
        used += 1
        below += bool((d < g).any())
        for _ in range(states):
            s = random_state(rng, ye, ze, m)
            if s is None:
                continue
            y, z = s
            p, q = y / ye - 1, z / ze - 1
            dp = ((1 - y - z) * (W @ y) - g * y) / ye
            dq = (g * y - d * z) / ze
            T = np.array([p, -p, q / b, -q / b, (p - q) / m, (q - p) / m])
            dT = np.array([dp, -dp, dq / b, -dq / b, (dp - dq) / m, (dq - dp) / m])
            tested += 1
            bad += dT[T >= T.max() * (1 - EPS)].max() >= 0
    return used, below, tested, bad


for name, control in (("A, 2 % above the limit", False), ("B, control, d = 0.05 g", True)):
    used, below, tested, bad = run(20261222, control)
    print(f"{name}: {used} networks ({below} with d < g in some city), {tested} states, "
          f"{bad} where a largest term does not decrease")

print("limit of d/g, rounded up, for total infection rate w = sum_j W_ij:")
for r in (1.1, 1.5, 2, 3, 5, 10, 50):
    ratio = limit(np.array([1.0]), np.array([float(r)]))[0]
    print(f"  w/g = {r:>4}: d/g > {np.ceil(ratio * 1000) / 1000:.3f}")
