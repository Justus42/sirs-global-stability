#!/usr/bin/env python3
"""Numerical samples for the review of pull request 34 (a hint, not evidence). Needs numpy, scipy.

1. V' <= 0 and V >= 0 at random states, also near y = 0 and z = 0; control: wrong weights must fail.
2. R0 <= 1, half of the cases with R0 = 1: max_i y_i / v_i decreases; control: a random v must fail.
3. R0 > 1: starts with one city at y = 1e-10 converge to the endemic equilibrium; near it V decreases.
"""
import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(34)


def field(W, g, d):
    n = len(g)
    return lambda t, s: np.r_[(1 - s[:n] - s[n:]) * (W @ s[:n]) - g * s[:n], g * s[:n] - d * s[n:]]


def R0(W, g):
    return max(abs(np.linalg.eigvals(W / g[:, None])))


def random_W(n):
    """Sparse, and irreducible because it contains a cycle through all cities."""
    W = rng.lognormal(0, 1.5, (n, n)) * (rng.random((n, n)) < .4)
    p = rng.permutation(n)
    for a in range(n):
        W[p[a], p[(a + 1) % n]] += rng.lognormal(0, 1)
    return W


def random_state(n):
    a = rng.dirichlet([.5] * 3, n)
    return a[:, 1], a[:, 2]


def endemic(W, g, d):
    y = 1 / (1 + g / d)
    for _ in range(200000):
        F = W @ y
        new = F / (g + (1 + g / d) * F)
        if max(abs(new - y)) < 1e-15:
            break
        y = new
    return 1 - y - g / d * y, y, g / d * y


def weights(W, a, b):
    A = a[:, None] * W * b[None, :]
    c = np.linalg.svd((np.diag(A.sum(1)) - A).T)[2][-1]
    return c / c[np.argmax(abs(c))]


def V(c, a, b, k, x, y, z):
    return np.sum(c * ((x - a - a * np.log(x / a)) + (y - b - b * np.log(y / b))
                       + b * (z * np.log(z / k) - z + k)))


def Vdot(c, a, b, k, W, g, d, x, y, z):
    dy, dz = x * (W @ y) - g * y, g * y - d * z
    return np.sum(c * ((1 - a / x) * -(dy + dz) + (1 - b / y) * dy + b * np.log(z / k) * dz))


def part1():
    top, low, wrong, count = -np.inf, np.inf, 0, 0
    for _ in range(300):
        n = rng.integers(1, 7)
        W, g, d = random_W(n), rng.lognormal(0, 1.5, n), rng.lognormal(0, 2, n)
        W *= rng.uniform(1.02, 6) / R0(W, g)
        a, b, k = endemic(W, g, d)
        c, cw = weights(W, a, b), rng.lognormal(0, 2, n)
        for q in range(200):
            if q % 4 == 0:
                y, z = random_state(n)
            elif q % 4 == 1:
                y = 10 ** rng.uniform(-9, -1, n)
                z = (1 - y) * rng.random(n)
            elif q % 4 == 2:
                z = 10 ** rng.uniform(-9, -1, n)
                y = (1 - z) * rng.random(n)
            else:
                y, z = b * (1 + 1e-2 * rng.normal(size=n)), k * (1 + 1e-2 * rng.normal(size=n))
            x = 1 - y - z
            if min(x.min(), y.min(), z.min()) <= 1e-14:
                continue
            count += 1
            top = max(top, Vdot(c, a, b, k, W, g, d, x, y, z) / np.sum(c * g * b))
            low = min(low, V(c, a, b, k, x, y, z))
            wrong += n > 1 and Vdot(cw, a, b, k, W, g, d, x, y, z) > 1e-9 * np.sum(cw * g * b)
    print(f"1. {count} states: largest V'/scale {top:.2e}, smallest V {low:.2e}; "
          f"control, wrong weights: V' > 0 at {wrong} states")


def part2():
    worst, control, at1, below = -np.inf, 0, 0, 0
    for m in range(120):
        n = rng.integers(1, 6)
        W, g, d = random_W(n), rng.lognormal(0, 1, n), rng.lognormal(0, 1, n)
        W *= (1 if m % 2 == 0 else rng.uniform(.3, .99)) / R0(W, g)
        w, vec = np.linalg.eig(W / g[:, None])
        v = abs(vec[:, np.argmax(w.real)].real)
        y, z = random_state(n)
        if m % 3 == 0:
            y, z = y * 1e-4, z * 1e-4
        s = solve_ivp(field(W, g, d), (0, 2000), np.r_[y, z], method='LSODA', rtol=1e-10,
                      atol=1e-14, t_eval=np.r_[0, np.geomspace(1e-3, 2000, 300)])

        def step(v):
            M = (s.y[:n] / v[:, None]).max(0)
            return ((M[1:] - M[:-1]) / M[:-1])[M[:-1] > 1e-9].max()
        worst = max(worst, step(v))
        control += n > 1 and step(rng.lognormal(0, 1, n)) > 1e-6
        if m % 2 == 0:
            at1 = max(at1, s.y[:, -1].max())
        else:
            below = max(below, s.y[:, -1].max())
    print(f"2. largest relative step of max y/v {worst:.2e}; control, random v: grows in {control} of "
          f"120; largest y or z at t = 2000: {at1:.1e} (R0 = 1), {below:.1e} (R0 < 1)")


def phi(r):
    """r - log(1 + r) without cancellation."""
    return np.where(abs(r) < 1e-2, r**2/2 - r**3/3 + r**4/4 - r**5/5 + r**6/6 - r**7/7, r - np.log1p(r))


def ent(r):
    """(1 + r) log(1 + r) - r without cancellation."""
    return np.where(abs(r) < 1e-2, r**2/2 - r**3/6 + r**4/12 - r**5/20 + r**6/30, (1+r)*np.log1p(r) - r)


def part3():
    far, grow = 0, -np.inf
    for m in range(120):
        n = rng.integers(1, 6)
        W, g, d = random_W(n), rng.lognormal(0, 1, n), rng.lognormal(0, 1.5, n)
        W *= rng.uniform(1.1, 5) / R0(W, g)
        a, b, k = endemic(W, g, d)
        y, z = random_state(n)
        if m % 3 == 0:
            y = np.zeros(n)
            y[rng.integers(n)] = 1e-10
            z = rng.random(n) * (1 - 1e-9)
        s = solve_ivp(field(W, g, d), (0, 1200 / min(d.min(), 1)), np.r_[y, z], method='LSODA',
                      rtol=1e-10, atol=1e-22)
        far = max(far, abs(s.y[:, -1] - np.r_[b, k]).max())
        # deviations p = y - y*, q = z - z* from the equilibrium, exact equations
        F, small, c = W @ b, min(a.min(), b.min(), k.min()), weights(W, a, b)
        s = solve_ivp(lambda t, s: np.r_[-(s[:n] + s[n:]) * F + (a - s[:n] - s[n:]) * (W @ s[:n])
                                         - g * s[:n], g * s[:n] - d * s[n:]],
                      (0, 60 / min(d.min(), 1)), 1e-3 * small * rng.choice([-1, 1], 2 * n),
                      method='LSODA', rtol=1e-11, atol=1e-14 * small)
        v = np.array([np.sum(c * (a * phi(-(p[:n] + p[n:]) / a) + b * phi(p[:n] / b)
                                  + b * k * ent(p[n:] / k))) for p in s.y.T])
        grow = max(grow, (np.diff(v) / v[:-1])[v[:-1] > 1e-12 * v[0]].max())
    print(f"3. largest distance to the equilibrium at the end {far:.1e}; "
          f"largest relative step of V near it {grow:.1e}")


part1()
part2()
part3()
