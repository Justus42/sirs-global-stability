"""Does the start decide the outcome in the history-based model (cross-protection only)?

Part A: strain 2 cannot invade E1 (invasion number 0.9 to 0.999). Does it ever survive from a random start?
Part B: just outside the region where the coexistence equilibrium is unstable: is there a second, oscillating
attractor beside the stable equilibrium? One start close to the equilibrium, three random ones.

Variables: S, R1, R2, P, log Y1, log Y2 (all infected with strain i) and the shares f1 = J1/Y1, f2 = J2/Y2.
Usage: arrival_order.py A|B single|reset number_of_seeds
"""
import sys
from collections import Counter
from multiprocessing import Pool
import numpy as np
from numba import njit
from history_model import draw, equilibrium


# Dormand-Prince coefficients: stages and error estimate
A = np.array([[0.0, 0, 0, 0, 0, 0], [1 / 5, 0, 0, 0, 0, 0], [3 / 40, 9 / 40, 0, 0, 0, 0],
              [44 / 45, -56 / 15, 32 / 9, 0, 0, 0],
              [19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729, 0, 0],
              [9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656, 0],
              [35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84]])
E = np.array([71 / 57600, 0, -71 / 16695, 71 / 1920, -17253 / 339200, 22 / 525, -1 / 40])


@njit(cache=True)
def rhs(z, q, reset, d):
    b1, b2, a12, a21, g1, g2, w1, w2, w3 = q
    S, R1, R2, P, u, v, f1, f2 = z
    Y1, Y2 = np.exp(min(u, 0.0)), np.exp(min(v, 0.0))
    F1, F2 = b1 * Y1, b2 * Y2
    d[0] = -(F1 + F2) * S + w1 * R1 + w2 * R2 + (w3 * P if reset else 0.0)
    d[1] = g1 * (1 - f1) * Y1 - a12 * F2 * R1 - w1 * R1 + (0.0 if reset else w2 * P)
    d[2] = g2 * (1 - f2) * Y2 - a21 * F1 * R2 - w2 * R2 + (0.0 if reset else w1 * P)
    d[3] = g1 * f1 * Y1 + g2 * f2 * Y2 - (w3 if reset else w1 + w2) * P
    d[4] = b1 * (S + a21 * R2) - g1
    d[5] = b2 * (S + a12 * R1) - g2
    d[6] = b1 * (a21 * R2 * (1 - f1) - S * f1)
    d[7] = b2 * (a12 * R1 * (1 - f2) - S * f2)


@njit(cache=True)
def integrate(z, q, reset, T, windows, tol):
    """Dormand-Prince 5(4). Returns min and max of log Y1, log Y2 on equal time windows, and the last state."""
    out = np.empty((windows, 4))
    out[:, 0:2], out[:, 2:4] = 1e300, -1e300
    k = np.empty((7, 8))
    t, h, steps = 0.0, 1e-3, 0
    z = z.copy()
    rhs(z, q, reset, k[0])
    while t < T and steps < 60_000_000:
        steps += 1
        h = min(h, T - t + 1e-12)
        for s in range(1, 7):
            y = z.copy()
            for r in range(s):
                y += h * A[s, r] * k[r]
            rhs(y, q, reset, k[s])
        e = 0.0
        for i in range(8):
            err = 0.0
            for r in range(7):
                err += E[r] * k[r, i]
            e = max(e, abs(h * err) / (tol if i in (4, 5) else tol * (1e-3 + abs(y[i]))))
        if e <= 1:
            t += h
            z = y
            k[0] = k[6]
            w = min(int(windows * t / T), windows - 1)
            for i in range(2):
                out[w, i] = min(out[w, i], z[4 + i])
                out[w, 2 + i] = max(out[w, 2 + i], z[4 + i])
        h *= min(4.0, max(0.2, 0.9 * (e + 1e-12) ** -0.2))
    return out, z, t >= T


def random_start(rng):
    x = np.maximum(rng.dirichlet(np.full(8, 0.6)), 1e-6)  # S I1 I2 J1 J2 R1 R2 P
    return convert(x / x.sum())


def convert(x):
    S, I1, I2, J1, J2, R1, R2, P = x
    return np.array([S, R1, R2, P, np.log(I1 + J1), np.log(I2 + J2), J1 / (I1 + J1), J2 / (I2 + J2)])


def part_a(args):
    seed, closure = args
    rng = np.random.default_rng([seed, closure == "reset"])
    p = [np.broadcast_to(v, 1)[0] for v in draw(rng, 1, "wide")]
    a12, a21, g1, g2 = p[2:6]
    w1, w2, w3 = np.maximum(p[6:9], 1e-3)
    R1, target = 1 + 10 ** rng.uniform(-1, 1), 1 - 10 ** rng.uniform(-3, -1)
    R2 = target / (1 / R1 + a12 * (1 - 1 / R1) * g1 / (g1 + w1))
    if R2 <= 1:
        return "R2 <= 1"
    q = np.array([R1 * g1, R2 * g2, a12, a21, g1, g2, w1, w2, w3])
    T = 40 / (g2 * (1 - target)) + 40 / min(w1, w2, w3)
    for _ in range(4):
        out, z, ok = integrate(random_start(rng), q, closure == "reset", T, 20, 1e-8)
        if not ok or not np.isfinite(z).all():
            return "failed"
        if not (out[-1, 3] < -12 and out[-1, 3] < out[-5, 3]):
            return "stays", seed, q.tolist(), out[[0, 5, 10, 15, 19], 3].tolist()
    return "dies out"


def part_b(args):
    seed, closure = args
    rng = np.random.default_rng([seed, 7, closure == "reset"])
    p = draw(rng, 60000, "wide")
    x, R1, R2, J = equilibrium(p, closure)
    m = np.linalg.eigvals(J).real.max(1)
    cand = np.where((m > 1e-5) & (R1 < 20) & (R2 < 20))[0]
    if not len(cand):
        return "no unstable draw"
    k = np.linspace(0, 1.5, 3001)  # change one force of infection until the equilibrium is stable
    base = [np.broadcast_to(v, m.shape)[cand[0]] for v in p]
    par = [np.full(k.size, v) for v in base]
    par[rng.integers(2)] *= 10 ** (rng.choice([-1, 1]) * k)
    x, R1, R2, J = equilibrium(par, closure)
    m = np.linalg.eigvals(J).real.max(1)
    stable = np.where(m < 0)[0]
    if not len(stable):
        return "never stable"
    j = min(stable[0] + int(rng.integers(1, 40)), k.size - 1)
    if m[j] > -1e-6:
        return "too close to the border"
    c = [v[j] for v in par]
    q = np.array([R1[j] * c[4], R2[j] * c[5], *c[2:]])
    T = min(max(40 / -m[j], 100 / min(c[6:9])), 2e6)
    ends = []
    for i in range(4):
        start = convert(x[j] * (1 + 0.01 * rng.uniform(-1, 1, 8))) if i == 0 else random_start(rng)
        out, z, ok = integrate(start, q, closure == "reset", T, 20, 1e-8)
        size = out[:, 2] - out[:, 0]
        ends.append((float(size[-1]), float(size[-6])) if ok and np.isfinite(z).all() else (np.nan, np.nan))
    cyc = [e for e in ends[1:] if e[0] > 0.2 and e[0] > 0.98 * e[1]]
    settled = all(e[0] < 0.05 or e[0] < 0.7 * e[1] for e in ends)
    label = "equilibrium and oscillation" if cyc and ends[0][0] < 0.02 else "one attractor" if settled else "unclear"
    return label, seed, q.tolist(), float(R1[j]), float(R2[j]), float(m[j]), T, ends


if __name__ == "__main__":
    part, closure, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    integrate(np.array([.5, .1, .1, .1, -3., -3., .1, .1]), np.ones(9), False, 1.0, 2, 1e-6)  # compile once
    with Pool(4) as pool:
        r = pool.map({"A": part_a, "B": part_b}[part], [(s, closure) for s in range(n)], chunksize=1)
    print(part, closure, dict(Counter(v if isinstance(v, str) else v[0] for v in r)))
    for v in [v for v in r if not isinstance(v, str) and v[0] != "one attractor"][:8]:
        print("   ", v)
