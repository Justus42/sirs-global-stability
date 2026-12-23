"""V along simulated networks of 1 to 4 cities that all satisfy (d).  V needs no history, so any start with x <= 1 and z > 0 is allowed.
Controls: V without the terms U_i, and V without the logarithmic terms.  Usage: network.py SEED COUNT [extended]
extended: cities with (e) of section 8a that violate (d), mixed with cities that satisfy (d)."""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from city import admissible, city, extended

h = lambda q: q - 1 - np.log(q)


def draw(rng):
    """raw rates (births included), hypothesis (d), often close to its boundary"""
    al, ga = np.exp(rng.uniform(-2, 2, 2))
    ka = ga * rng.choice([0, rng.random()])
    r, G = al + ka, (al + ka) * ga / (al + ga)
    slow = rng.random() < .7
    nu = G * (rng.choice([0.003, 0.05, rng.random()]) if slow else 1 + rng.exponential(2))
    top = G * min(r, ga) / (ga - ka)
    if not slow:
        top = min(top, G)
    top = min(top, 20 * G)
    return al, ka, ga, top * rng.choice([1, rng.random(), .05]), nu, G


def draw_extended(rng):
    """rates and x* of a city with (e) that violates (d)"""
    while True:
        al, ga = np.exp(rng.uniform(-2, 2, 2))
        ka = ga * rng.choice([0, rng.random()])
        G = (al + ka) * ga / (al + ga)
        nu = G * rng.choice([0.003, 0.05, rng.random()])
        de = G * min(al + ka, ga) / (ga - ka) * np.exp(rng.exponential(1.5))
        xs = 1 / (1 + np.exp(rng.uniform(-3, 3)))
        c = city(al, ka, ga, de, nu, 1 / xs - 1)
        if extended(c) and not admissible(c):
            return (al, ka, ga, de, nu, G), xs


def slope_integral(z, zs, l, R, P, de, nu, G, M, Js):
    """U_i(z)/Js: integral of g from z* to z, in the units of the proof (time 1/Gamma, mass M = a*+y*)"""
    d, n = de / G, nu / G
    q, zq = (z - zs) / M, zs / M
    b = d * zq
    slow = n <= 1
    rho = d * d * P / ((1 + d) * R) if slow else d * d / (n * l / M * R)
    F = lambda Q: Q - zq * np.log((zq + Q) / zq)                          # integral of Q/(z*+Q)
    up = rho * np.clip(q, 0, 1) ** 2 / 2
    c = b / (l / M * R) if slow else 1.0
    cut = -1 / d if slow else 0.0
    mid = np.where(q < 0, c * F(np.maximum(np.minimum(q, 0), max(cut, -zq * (1 - 1e-15)))), 0) if slow else 0
    low = np.where(q < cut, F(np.minimum(q, cut)) - F(cut), 0) if cut > -zq else 0
    return up + mid + low


def network(rng, ext=False):
    n = rng.integers(1, 5)
    al, ka, ga, de, nu, G = np.array([draw(rng) for _ in range(n)]).T
    xs = 1 / (1 + np.exp(rng.uniform(-3, 3, n)))
    if ext:
        for i in range(n):
            if i == 0 or rng.random() < .7:
                (al[i], ka[i], ga[i], de[i], nu[i], G[i]), xs[i] = draw_extended(rng)
    A, r = nu + de, al + ka
    P = 1 / xs - 1
    M = A * (1 - xs) / (G + de)
    Js = G * M
    as_ = Js / r
    ys = al * as_ / ga
    zs = A / de - xs - M
    WA, WI = (rng.exponential(1, (n, n)) * (rng.random((n, n)) < .7) + 1e-3 for _ in range(2))
    mix = rng.choice([0, 1, rng.random()])
    WA, WI = WA * (1 - mix), WI * mix                                     # mix = 0: only the first stage infects
    f = Js / (xs * (WA @ as_ + WI @ ys))
    WA, WI = WA * f[:, None], WI * f[:, None]
    bA, bI = xs[:, None] * WA * as_, xs[:, None] * WI * ys
    w, v = np.linalg.eig(((bA + bI) / Js[:, None]).T)
    c = np.abs(v[:, np.argmin(abs(w - 1))].real) / Js
    Qy = c @ bI
    # start: anywhere with x <= 1, z > 0
    x0 = np.minimum(1, xs * np.exp(rng.uniform(-3, 3, n)))
    tot = A / de - x0
    I0 = np.minimum(tot * .98, M * np.exp(rng.uniform(-3, 3, n)))
    sh = rng.random(n)

    def rhs(t, s):
        x, a, y = np.exp(s).reshape(3, n)
        J = WA @ a + WI @ y
        return np.r_[(A * (1 - x) - de * (a + y)) / x - J, x * J / a - r, al * a / y - ga]

    T = 30 / min(r.min(), ga.min(), A.min(), G.min())
    t = np.linspace(0, 1, 6000) ** 2 * T
    sol = solve_ivp(rhs, (0, T), np.log(np.r_[x0, I0 * sh, I0 * (1 - sh)]), method="LSODA", t_eval=t, rtol=1e-10, atol=1e-11)
    if not sol.success:
        return None
    x, a, y = np.exp(sol.y).reshape(3, n, -1)
    V, U, L = np.zeros((3, len(sol.t)))
    for i in range(n):
        e, v = a[i] / as_[i], y[i] / ys[i]
        th = min(1.0, ga[i] / r[i])
        V += c[i] * (xs[i] * h(x[i] / xs[i]) + as_[i] * h(e)) + Qy[i] / ga[i] * h(v)
        if th < 1 - 1e-9:
            lt = (np.log((1 - th) * v + th * e) - (1 - th) * np.log(v) - th * np.log(e)) / ((1 - th) * r[i])
        else:
            lt = h(v / e) / r[i]
        L += c[i] * Js[i] * lt
        z = A[i] / de[i] - x[i] - a[i] - y[i]
        U += c[i] * Js[i] / G[i] * slope_integral(z, zs[i], xs[i], 1 + P[i], P[i], de[i], nu[i], G[i], M[i], Js[i])
    size = (V + U + L)[0]
    up = lambda W: np.diff(W).max() / size
    return up(V + U + L), up(V), up(V + U), abs(x[:, -1] / xs - 1).max()


if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]))
    res = [q for q in (network(rng, "extended" in sys.argv) for _ in range(int(sys.argv[2]))) if q]
    q = np.array(res)
    print(f"networks {len(q)}")
    for name, col in (("V of the proof", 0), ("control: without U_i", 1), ("control: without the logarithmic terms", 2)):
        print(f"{name:42s} increases in {(q[:, col] > 1e-7).sum():4d}, largest relative step up {q[:, col].max(): .1e}")
    print(f"distance to the equilibrium at the end: median {np.median(q[:, 3]):.1e}, largest {q[:, 3].max():.1e}")
