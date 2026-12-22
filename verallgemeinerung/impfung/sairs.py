"""SAIRS with vaccination, V' computed directly from the vaccinated model on random networks and states.

python sairs.py proven seed    nu <= ka <= ga (theorem, part b)
python sairs.py open seed      ka < nu <= ga and (S): function of section 7, NOT proven
either of these with a third argument: one weight changed, V' > 0 must be found (control)
python sairs.py first seed     one city, SEIRS close to R0 = 1: the first attempt, V' > 0 must be found
(S): (nu - ka)(mu + de + nu) <= al (mu + nu)
"""
import sys
import numpy as np
from model import equilibrium, couplings, random_states, rhs, derived
from search import sairs


def draw(rng, mode):
    n = rng.integers(1, 5)
    ln = lambda *s: np.exp(rng.normal(0, 1.5, s))
    al, ga, de, mu = ln(n), ln(n), ln(n), ln(n) * rng.choice([0, 1])
    if mode == "proven":
        ka = ga * rng.uniform(0, 1, n)
        nu = ka * rng.uniform(0, 1, n)
    else:
        nu = ga * rng.uniform(0, 1, n)
        ka = nu * rng.uniform(0, 1, n) * rng.choice([0, 1])
        if ((nu - ka) * (mu + de + nu) > al * (mu + nu)).any():
            return None
    ring = np.zeros((n, n))
    ring[np.arange(n), (np.arange(n) + 1) % n] = 1
    P = sairs(al, ka, ga, mu, nu, de, ln(n, n) * rng.choice([0, 1]), ln(n, n) * np.maximum(ring, rng.random((n, n)) < .5))
    P["W"] *= (1 + 10**rng.uniform(-3, 1)) / np.abs(np.linalg.eigvals(derived(P)[3])).max()
    return P, (al, ka, ga, mu, nu, de)


def extra(mode, p, X0, eq, C):
    """rh, top, and weights of G(shifted z), G(y), L per city; shifted z = top - x - a - rh*y."""
    al, ka, ga, mu, nu, de = p
    x, I, z = eq
    n = len(x)
    a, y, A, g, r = I[:n], I[n:], mu + nu + de, ga + mu, al + ka + mu
    if mode == "proven":
        rh, e, dh = 1 + 0 * x, 0 * x, de
    else:
        rh = 1 - (nu - ka) / al
        dh, e = de / rh, de / rh - de                         # return rate of shifted z beyond births, extra return a -> x
    zs = X0 - x - a - rh * y
    M = (a + rh * y) / X0
    D, S = C * dh * zs, C * e * a
    kh = ka - nu if mode == "proven" else 0 * x
    p_ = kh * a / (kh * a + (g - (A - dh)) * rh * y)
    th = a / (a + rh * y) - p_
    k = th * M * (D + S) / (g * y)
    return rh, zs, (D + S) * M / (A * zs), k, C * r * a / ((1 - th) * r), th


def main(mode, seed, control, nets=600, m=2500):
    rng = np.random.default_rng(seed)
    used = pos = pn = 0
    worst = -np.inf
    while used < nets:
        got = draw(rng, mode)
        if got is None:
            continue
        P, p = got
        eq = equilibrium(P)
        if eq is None or min(e.min() for e in eq) < 1e-9:
            continue
        x, I, z = eq
        n = len(x)
        _, X0, _, _ = derived(P)
        C, B, v, F = couplings(P, eq)
        rh, zs, w, k, KL, th = extra(mode, p, X0, eq, C)
        if control:
            w = w / 3
        X, Y, Z = random_states(rng, eq, P["city"], m)
        dX, dY, dZ = rhs(P, X, Y, Z)
        zz, dzz = X0 - X - Y[:, :n] - rh * Y[:, n:], -dX - dY[:, :n] - rh * dY[:, n:]
        ok = (zz > 0).all(1)
        a, y, da, dy = Y[:, :n] / I[:n], Y[:, n:] / I[n:], dY[:, :n] / I[:n], dY[:, n:] / I[n:]
        mix = (1 - th) * y + th * a
        with np.errstate(all="ignore"):
            parts = np.concatenate([C * (1 - x / X) * dX, v / F * (1 - I / Y) * dY, w * (1 - zs / zz) * dzz, k * (1 - 1 / y) * dy * I[n:],
                                    KL * (((1 - th) * dy + th * da) / mix - (1 - th) * dy / y - th * da / a)], 1)[ok]
        if len(parts) == 0:
            continue
        q = parts.sum(1) / np.abs(parts).sum(1)
        used += 1
        pos += int((q > 1e-9).sum())
        pn += (q > 1e-9).any()
        worst = max(worst, q.max())
    print(f"{mode}{' CONTROL (weight of G(shifted z) divided by 3)' if control else ''} seed {seed}: {used} networks, V' > 0 in {pos} states ({pn} networks), largest V'/scale {worst:.2g}")


def first(seed):
    """de z* = nu x* + ga y*; V with G(z), G(y), L, weights l M and a* (section 7).  Units: al a* = 1, mu = ka = 0."""
    h = lambda r: r - 1 - np.log(r)
    rng = np.random.default_rng(seed)
    for M, n in ((.3, 1.), (1e-2, 1e2), (1e-5, 1e4), (1e-7, 1e6)):
        c, y = .9 * (1 - M), M / 11
        a = M - y
        eq = np.array([c, a, y, 1 - c - M])
        S = np.concatenate([rng.dirichlet([.3] * 4, 200000), eq * np.exp(rng.normal(size=(200000, 4)) * .5)]) + 1e-15
        s, ep, v, u = (S / S.sum(1, keepdims=True) / eq).T
        T, w = ep / v - 1, M * (1 + n) / (1 + n * M)
        E = (n * h(s) + (1 + n) * (np.log(s) - u + u / s) + w * (1 - 1 / u) * ((1 + n) * u - n * s - v) + a * (1 - 1 / v) * (v - ep)
             + h(ep / v) + (a / y - 1) * T**2 * v / ep)
        print(f"first attempt, M = {M:g}, n = {n:g}: city term negative (V' > 0 possible) in {int((E < -1e-9 * (1 + n)).sum())} of 400000 states, min {E.min():.3g}")


if __name__ == "__main__":
    first(int(sys.argv[2])) if sys.argv[1] == "first" else main(sys.argv[1], int(sys.argv[2]), len(sys.argv) > 3)
