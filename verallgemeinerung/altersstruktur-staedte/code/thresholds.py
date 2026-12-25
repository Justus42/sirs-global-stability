"""Where does Lemma 1 start to fail for constant g = c w and a finite life span?  (float search, hint only)

Time unit: mean duration of immunity (w = 1).  T = life span.  The force of infection is a train of up to five
pulses with free sizes and pauses.  Reported is the smallest c at which the search finds a violation, so an
UPPER bound for the true limit.
  one city, separable contacts   needs  i - j < 0  with sigma = 1        (several equilibria in one city)
  network of cities              needs  i - |j| < 0 with any sigma       (Theorem 3: several equilibria in two cities)
Last line: constant b, g, w in every city, only h depends on age; there the limit is where j/i reaches -1.
"""
from multiprocessing import Pool
import numpy as np
from numba import njit


@njit(cache=True, error_model="numpy")
def value(x, c, T, free):
    n = len(x) // 3
    s, i, r, p, D, W, best = 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1e9
    for k in range(n):
        W += np.exp(x[n + k])
    for k in range(n):
        z, t = np.exp(min(max(x[k], -6.0), 4.5)), T * np.exp(x[n + k]) / W
        sig = np.tanh(3 * x[2 * n + k]) if free else 1.0
        e, m = np.exp(-z), -np.expm1(-z)
        D += (1 - sig) * s * m + p * m + sig * s * (m - z * e)
        p = p * e + sig * s * z * e
        i, s = i + s * m, s * e
        if k > 0 and i > 1e-10:
            best = min(best, D / i)
        if k == n - 1:
            break
        eg, ew = np.exp(-c * t), np.exp(-t)
        q = c * (ew - eg) / (c - 1)
        j = i - D
        rho = p - j
        r, i, rho, D = i * q + r * ew, i * eg, j * q + rho * ew, D * eg
        s, p = 1 - i - r, rho + i - D
    return best


@njit(cache=True)
def climb(c, T, n, free, seed, starts, steps):
    np.random.seed(seed)
    B = 1e9
    for _ in range(starts):
        x = np.random.normal(0, 1.5, 3 * n)
        f, size = value(x, c, T, free), 0.8
        for _ in range(steps):
            y = x.copy()
            if np.random.random() < 0.5:
                y += size * np.random.normal(0, 1, 3 * n)
            else:
                y[np.random.randint(3 * n)] += 3 * size * np.random.normal()
            fy = value(y, c, T, free)
            if fy < f:
                x, f, size = y, fy, size * 1.3
            else:
                size = max(size * 0.97, 1e-5)
        B = min(B, f)
        if B < -1e-6:
            break
    return B


def limit(job):
    T, free = job
    lo, hi = 2.0, 4000.0
    while hi / lo > 1.005:
        mid = (lo * hi)**0.5
        if min(climb(mid, T, n, free, 7, 60, 8000) for n in (3, 5)) < -1e-6:
            hi = mid
        else:
            lo = mid
    return hi


@njit(cache=True)
def lowest(c, J, A, h):
    """min over age of j/i for constant b = 1, g = c, w = 1 (RK4)."""
    def f(i, r, j, q):
        return J * (1 - i - r) - c * i, c * i - r, J * (1 - i - r) - J * (j + q) - c * j, c * j - q
    i = r = j = q = 0.0
    best = 1.0
    for _ in range(int(A / h)):
        k1 = f(i, r, j, q)
        k2 = f(i + h / 2 * k1[0], r + h / 2 * k1[1], j + h / 2 * k1[2], q + h / 2 * k1[3])
        k3 = f(i + h / 2 * k2[0], r + h / 2 * k2[1], j + h / 2 * k2[2], q + h / 2 * k2[3])
        k4 = f(i + h * k3[0], r + h * k3[1], j + h * k3[2], q + h * k3[3])
        i += h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        r += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        j += h / 6 * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])
        q += h / 6 * (k1[3] + 2 * k2[3] + 2 * k3[3] + k4[3])
        best = min(best, j / i)
    return best


if __name__ == "__main__":
    spans = (0.3, 1, 2, 3, 5, 10)
    with Pool(4) as pool:
        res = pool.map(limit, [(T, free) for T in spans for free in (False, True)], chunksize=1)
    print("life span / immunity   one city   network      (upper bounds for the limit of g/w)")
    for k, T in enumerate(spans):
        print(f"{T:12.1f} {res[2 * k]:18.2f} {res[2 * k + 1]:9.2f}")
    m = lambda c: min((lowest(c, x * c, 30 / c, 0.02 / (c * (1 + x))), x) for x in np.geomspace(0.1, 10, 400))
    lo, hi = 20.0, 200.0
    for _ in range(14):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if m(mid)[0] < -1 else (mid, hi)
    print(f"constant b, g, w per city: j/i reaches -1 at g/w = {hi:.2f}, with J/g = {m(hi)[1]:.2f}")
    print("control, g/w = 2 and 10:", *(f"{m(c)[0]:.3f}" for c in (2.0, 10.0)))
