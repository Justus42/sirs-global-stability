"""Numerical checks (floating point, no proof) of the storage function without kinks.

  python3 smooth.py city SEED      loss >= 0 for one city, nu <= 1 under (e) and nu > 1 under (d),
                                   with the susceptible fraction also above its value without infection
  python3 smooth.py network SEED   V' + sum c_i J_i* loss_i <= 0 on random networks, V' computed from
                                   the model by its definition
Units as in lean/SIRS/VaccinatedNetwork/City.lean.
"""
import sys
import numpy as np

mode, seed = sys.argv[1], int(sys.argv[2])
rng = np.random.default_rng(seed)
np.seterr(all="ignore")
h = lambda x: x - 1 - np.log(x)


def lu(n, a, b):
    return np.exp(rng.uniform(a, b, n))


def constants(d, nu, P):
    """weights and points of the storage function: c0, g0, rho, n, z*"""
    R, A = 1 + P, nu + d
    l = (1 + d) / (A * P)
    n = nu * l
    slow = nu <= 1
    c0 = np.where(slow, (A * P / (1 + d) + nu) / R, 1.0)
    rho = np.where(slow, d * d * P / ((1 + d) * R), d * d / (np.maximum(n, 1e-300) * R))
    return R, A, l, n, c0, 1 - c0, rho, (1 + n) / d


def slope(z, d, nu, P):
    R, A, l, n, c0, g0, rho, zs = constants(d, nu, P)
    X = zs / z - 1
    second = np.where(n > 0, np.maximum(X - 1 / np.where(n > 0, n, 1), 0), 0)
    return np.where(z < zs, -(c0 * np.maximum(X, 0) + g0 * second), rho * np.clip(z - zs, 0, 1))


def loss(s, e, v, z, d, nu, ka, ga, a, y, th, P, variant="smooth"):
    R, A, l, n, c0, g0, rho, zs = constants(d, nu, P)
    D = n * (s - 1) - d * (z - zs)
    g = slope(z, d, nu, P)
    if variant == "none":
        g = 0 * g
    if variant == "double":
        g = np.where(z < zs, g, 40 * g)
    dz = ka * a * e + ga * y * v - 1 + D
    terms = [h(1 / s), (s - 1) / s * D, -g * dz, h(1 + th * (e / v - 1))]
    return sum(terms), sum(np.abs(t) for t in terms)


def city(N, fast, variant="smooth"):
    al, ga = lu(N, -6, 6), lu(N, -6, 6)
    ka = ga * np.where(rng.random(N) < 0.3, 0, rng.random(N))
    G = (al + ka) * ga / (al + ga)
    al, ka, ga = al / G, ka / G, ga / G
    r, m = al + ka, al + ga
    a, y, th = ga / m, al / m, np.minimum(1, ga / r)
    P = lu(N, -6, 6)
    lam = np.maximum(ga - 1, 1e-300) / th
    if fast:
        nu = 1 + lu(N, -7, 7)
        d = np.minimum(1, 1 / lam) * np.where(rng.random(N) < 0.5, 1, rng.random(N))
        cond = np.ones(N, bool)
    else:
        nu = np.where(rng.random(N) < 0.1, 1, np.minimum(1, lu(N, -9, 1)))
        d = lu(N, -7, 7)
    R, A, l, n, c0, g0, rho, zs = constants(d, nu, P)
    if not fast:
        L, B = d * lam, (1 + n) * P / R
        Xi = L * L * P / ((1 + d) ** 2 * R)
        cond = (Xi <= 2 - B) & (L * d / (A * R) <= d * B + np.sqrt(np.maximum(0, (1 + 2 * n) * (1 - Xi / 2))))
    smax = R * (1 + 0.95 * np.sqrt(P / R)) if fast else 30 * R
    Q = np.where(rng.random(N) < 0.5,
                 -zs * np.where(rng.random(N) < 0.5, rng.random(N), 1 - lu(N, -9, 0)), lu(N, -6, 2))
    top = np.minimum((1 - Q) / l, smax - 1)
    t = np.where(rng.random(N) < 0.5, rng.random(N), np.where(rng.random(N) < 0.5, lu(N, -9, 0), 1 - lu(N, -9, 0)))
    u = -1 + (top + 1) * t
    small = np.minimum(top, lu(N, -8, 2) * np.sign(rng.random(N) - 0.5))
    u = np.where(rng.random(N) < 0.3, small, u)
    I = 1 - l * u - Q
    T = np.where(rng.random(N) < 0.5, -rng.random(N) * (1 - 1e-6), lu(N, -8, 8))
    v = I / (1 + a * T)
    ok = (top > -1) & (u > -1) & (I > 1e-12) & (zs + Q > 0)
    F, size = loss(1 + u, v * (1 + T), v, zs + Q, d, nu, ka, ga, a, y, th, P, variant)
    bad = F < -1e-10 * (1 + size)
    k = ok & cond
    return k.sum(), (bad & k).sum(), (ok & ~cond).sum(), (bad & ok & ~cond).sum()


def network(K, states, weights=True):
    """one network, many states; returns the number of states with V' > - sum c J* loss"""
    al, ga = lu(K, -2, 2), lu(K, -2, 2)
    ka = ga * rng.random(K) * (rng.random(K) < 0.7)
    r, m = al + ka, al + ga
    G = r * ga / m
    d, nu = G * lu(K, -3, 1), G * np.minimum(1, lu(K, -4, 1))
    A = nu + d
    ast = rng.uniform(0.02, 0.6, K)                     # choose the equilibrium first
    yst = al * ast / ga
    Jst = r * ast
    # A (1 - x) = d (a + y) + J, in units of the susceptible fraction without infection
    scale = rng.uniform(0.1, 0.95, K) / ((d * (ast + yst) + Jst) / A)
    ast, yst, Jst = ast * scale, yst * scale, Jst * scale
    xst = 1 - (d * (ast + yst) + Jst) / A
    WA, WI = rng.random((K, K)) * (rng.random((K, K)) < 0.7), rng.random((K, K)) + 0.01
    f = Jst / (xst * (WA @ ast + WI @ yst))
    WA, WI = WA * f[:, None], WI * f[:, None]
    M = xst[:, None] * (WA * ast + WI * yst)
    ev, vec = np.linalg.eig(np.diag(M.sum(1)) - M.T)
    c = np.real(vec[:, np.argmin(abs(ev))])
    c = c / c.sum()
    assert (c > 0).all()
    if not weights:
        c = np.full(K, 1 / K)
    zst = A / d - xst - ast - yst
    x = xst * lu((states, K), -2, 2)
    a, y = ast * lu((states, K), -2, 2), yst * lu((states, K), -2, 2)
    f = np.maximum(1, (x + a + y) / (0.999 * A / d))
    x, a, y = x / f, a / f, y / f                       # keep z > 0
    z = A / d - x - a - y
    J = x * (a @ WA.T + y @ WI.T)
    dx, da, dy = A * (1 - x) - d * (a + y) - J, J - r * a, al * a - ga * y
    dz = -dx - da - dy
    th = np.minimum(1, ga / r)
    s, e, v = x / xst, a / ast, y / yst
    second = xst * c @ WI * yst                          # column sums, second stage
    S0 = ast + yst
    P = 1 / xst - 1
    dV = (c * ((1 - 1 / s) * dx + (1 - 1 / e) * da) + second / (al * ast) * (1 - 1 / v) * dy).sum(1)
    p, q = da / a, dy / y                                # logarithmic derivatives
    one = th > 1 - 1e-12
    w = th * e / ((1 - th) * v + th * e)
    dL = np.where(one, (1 - v / e) * (p - q), (w * (p - q) - th * (p - q)) / np.where(one, 1, 1 - th)) / r
    sg = slope(z / S0, d / G, nu / G, P) / S0
    dV = dV + (c * Jst * (dL + sg * dz / G)).sum(1)
    F, size = loss(s, e, v, z / S0, d / G, nu / G, ka / G, ga / G, ga / m, al / m, th, P)
    rhs = -(c * Jst * F).sum(1)
    tol = 1e-9 * (1 + (c * Jst * size).sum(1))
    return (dV > rhs + tol).sum(), len(dV)


if mode == "city":
    for fast in (False, True):
        k = np.sum([city(1_000_000, fast) for _ in range(4)], axis=0)
        print(f"{'nu > 1, (d)' if fast else 'nu <= 1, (e)'}: {k[0]} states, violated {k[1]}"
              + ("" if fast else f"; control, (e) violated: {k[2]} states, violated {k[3]}"))
        for var in ("none", "double"):
            k = city(1_000_000, fast, var)
            print(f"  control, slope {'0' if var == 'none' else 'times 40 above z*'}: {k[0]} states, violated {k[1]}")
else:
    for weights in (True, False):
        k = np.sum([network(int(rng.integers(2, 5)), 4000, weights) for _ in range(300)], axis=0)
        print(f"{'' if weights else '  control, equal weights: '}{k[1]} states on 300 networks, "
              f"V' > - sum c J* loss: {k[0]}")
