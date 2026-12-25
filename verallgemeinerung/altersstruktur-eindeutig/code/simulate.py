"""Age-structured SIRS with separable mixing, random rates with g(a) <= 2 w(a).

Scheme: age step = time step; in every step each cohort gets the pulse lam*dt, then the exact
linear flow.  M(t) = sup over the last life span of |ln J/J*| must not increase (BEWEIS.md,
section 4) and must tend to 0.  Floats only.
"""
import numpy as np
from multiprocessing import Pool

N, OMEGA = 400, 20.0
dt = OMEGA / N


def rates(rng, c):
    def steps(lo, hi):
        k = rng.integers(3, 8)
        cut = np.sort(rng.integers(0, N, k - 1))
        return np.exp(rng.uniform(np.log(lo), np.log(hi), k))[np.searchsorted(cut, np.arange(N), "right")]
    w = steps(0.02, 5)
    g = c * w * rng.uniform(0.3, 1, 1) * np.where(rng.random() < 0.5, 1.0, steps(0.1, 1))
    b = steps(1e-3, 10)
    h = steps(1e-3, 1) * np.exp(-0.03 * np.arange(N) * dt)
    return g, w, b, h


def flow(g, w):
    eg, ew = np.exp(-g * dt), np.exp(-w * dt)
    d = np.where(abs(g - w) > 1e-9, g - w, 1.0)
    q = np.where(abs(g - w) > 1e-9, g * (ew - eg) / d, g * dt * eg)
    return eg, ew, q


def equilibrium(J, b, h, F):
    eg, ew, q = F
    s, i, r, out = 1.0, 0.0, 0.0, 0.0
    for k in range(N):
        m = s * -np.expm1(-J * b[k] * dt)
        i += m
        r, i = i * q[k] + r * ew[k], i * eg[k]
        s = 1 - i - r
        out += h[k] * i * dt
    return out


def one(seed):
    rng = np.random.default_rng(seed)
    g, w, b, h = rates(rng, 2.0)
    F = flow(g, w)
    grid = np.exp(np.linspace(-9, 6, 120))
    phi = np.array([equilibrium(J, b, h, F) / J for J in grid])
    mono = np.all(np.diff(phi) < 1e-12 * phi[:-1])
    R0 = rng.uniform(1.5, 12)
    h = h * R0 / phi[0]
    lo, hi = 1e-9, 1e4
    for _ in range(80):
        mid = np.sqrt(lo * hi)
        lo, hi = (mid, hi) if equilibrium(mid, b, h, F) > mid else (lo, mid)
    Js, ends, worst = lo, [], 0.0
    for init in range(3):
        u = rng.dirichlet([1, 1, 1], N) if init else np.tile([1 - 1e-4, 1e-4, 0], (N, 1))
        s, i, r = u.T.copy()
        eg, ew, q = F
        hist = []
        for n in range(15 * N):
            J = np.sum(h * i) * dt
            hist.append(abs(np.log(J / Js)))
            s, i, r = [np.concatenate(([x0], x[:-1])) for x0, x in ((1, s), (0, i), (0, r))]
            m = s * -np.expm1(-J * b * dt)
            i = i + m
            r, i = i * q + r * ew, i * eg
            s = 1 - i - r
        hist = np.array(hist)
        M = np.array([hist[k:k + N + 1].max() for k in range(0, len(hist) - N, N // 4)])
        worst = max(worst, np.max(np.diff(M[5:])))  # after the initial cohorts died
        ends.append(M[-1])
    return seed, mono, R0, Js, max(ends), worst


if __name__ == "__main__":
    with Pool(4) as P:
        res = P.map(one, range(40))
    for seed, mono, R0, Js, end, worst in res:
        print(f"seed {seed:2} Phi falling {mono}  R0 {R0:5.2f}  J* {Js:9.4f}  final |ln J/J*| {end:.1e}  max rise of M {worst:+.1e}")
    print("all Phi falling:", all(r[1] for r in res), " worst final:", f"{max(r[4] for r in res):.1e}",
          " worst rise of M:", f"{max(r[5] for r in res):.1e}")
