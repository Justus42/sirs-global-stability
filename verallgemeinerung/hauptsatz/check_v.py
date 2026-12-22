"""Check of the function V in SATZ.md, directly from the model (no simplified formula is used).

usage: python3 check_v.py {ord|equal|closed|outside} [seconds] [control]
  ord      muS <= muI, muS <= muR, and muR <= muI whenever nu > gamma
  equal    three equal death rates, any vaccination rate
  closed   no births, no deaths
  outside  R0 > 1 threshold ignored condition (K): V as in the case nu >= gamma, may fail
A control scales the weight of the new term by 0.3; violations must then appear.
Floating point: a hint, not a proof."""
import sys, time
import numpy as np

mode = sys.argv[1]; seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 25
control = len(sys.argv) > 3
rng = np.random.default_rng(20261222)
lg = lambda s, n: np.exp(rng.normal(size=n) * s)


def rates(n):
    g, d = lg(1.7, n), lg(1.7, n)
    nu = lg(1.7, n) * (rng.random(n) < .8)
    if mode == 'closed':
        z = np.zeros(n); return g, d, nu, z, z, z
    m = lg(1.7, n)
    if mode == 'equal':
        return g, d, nu, m, m, m
    if mode == 'outside':
        return g, d, nu, m, lg(1.7, n), lg(1.7, n)
    mi, mr = m * (1 + lg(1.7, n)), m * (1 + lg(1.7, n))
    swap = (nu > g) & (mr > mi)
    return g, d, nu, m, np.where(swap, mr, mi), np.where(swap, mi, mr)


def weights(g, d, nu, ms, mi, mr, X, Y, Z):
    """t, w, k of one city: V contains G(x) + G(y) + w G(x+y+tz) + k G(z)."""
    r, a, e, D = g + mi, ms + nu, d + mr, d * Z
    if ms == 0:
        return 1., 1., d / (d + min(g, nu) + max(g - nu, 0)) if nu > g else D / (g * (X + Y + Z))
    rho = lambda t: r - t * g
    f = lambda t: t * e - d - t * rho(t)
    if nu >= g:
        t = ((r - e) + np.sqrt((r - e) ** 2 + 4 * g * d)) / (2 * g)
        return t, d * g / (e * r - d * g), d / (e + t * g)
    c = (r - a) / (g - nu); q = 1 - nu / g
    if c <= 0 or f(c) < -1e-9 * d:
        t = ((r - e) + np.sqrt((r - e) ** 2 + 4 * g * d)) / (2 * g)
        return t, d * g / (e * r - d * g), d / (e + t * g)
    if f(c) * Z >= q * rho(c) * X:
        A, B, C = g * Z, (e - r) * Z + q * g * X, -d * Z - q * r * X
        t = (-B + np.sqrt(B * B - 4 * A * C)) / (2 * A); P = X + Y + t * Z
        return t, D / (rho(t) * P), D / (g * P)
    P = X + Y + c * Z
    if f(c) > 1e-9 * d:
        return c, q * X * d / (P * f(c)), D / (g * P)
    return c, (1 + 2 * P / (c * Z)) * D / (rho(c) * P), D / (g * P)


t0 = time.time(); nets = bad = 0; worst = 0.
while time.time() - t0 < seconds:
    n = rng.integers(1, 5); g, d, nu, ms, mi, mr = rates(n)
    r, a, e = g + mi, ms + nu, d + mr
    # choose the equilibrium, then the matrix that belongs to it
    if mode == 'closed':
        X = rng.uniform(.02, .98, n) * d / (d + nu); Y = (1 - X * (1 + nu / d)) / (1 + g / d)
    else:
        X = rng.uniform(.02, .98, n) * ms * e / (a * e - d * nu)
        Y = (ms - a * X + d * nu * X / e) / (r - d * g / e)
    Z = (g * Y + nu * X) / e
    cs = lg(1.5, n) / Y * (rng.random(n) < .7)          # saturation y/(1+cs y)
    sat = lambda y: y / (1 + cs * y)
    W = lg(1.5, (n, n)); W *= (r * Y / (X * (W @ sat(Y))))[:, None]
    b = X[:, None] * W * sat(Y)[None, :]
    L = np.diag(b.sum(1)) - b                           # c with c b balanced
    cc = np.abs(np.linalg.svd(L.T)[2][-1])
    N = 1500; s = rng.choice([.05, .5, 1, 2.5, 5], size=(N, 1, 1))
    K = np.exp(rng.normal(size=(N, n, 3)) * s)
    x, y, z = X * K[..., 0], Y * K[..., 1], Z * K[..., 2]
    if mode == 'closed':
        S = x + y + z; x, y, z = x / S, y / S, z / S
    F = sat(y) @ W.T
    dx = ms - a * x + d * z - x * F; dy = x * F - r * y; dz = g * y + nu * x - e * z
    tw = np.array([weights(*q) for q in zip(g, d, nu, ms, mi, mr, X, Y, Z)])
    t, w, k = tw.T
    if control: w, k = .3 * w, .3 * k
    P, Ps = x + y + t * z, X + Y + t * Z
    T = np.stack([(1 - X / x) * dx, (1 - Y / y) * dy, w * (1 - Ps / P) * (dx + dy + t * dz), k * (1 - Z / z) * dz])
    V = (cc * T.sum(0)).sum(1); scale = (cc * np.abs(T).sum(0)).sum(1) + 1e-12
    q = (V / scale).max(); nets += 1; bad += q > 1e-9; worst = max(worst, q)
print(f'{mode}{" control" if control else ""}: {nets} networks, {nets*1500} states, networks with V\' > 0: {bad}, largest relative value {worst:.1e}')
