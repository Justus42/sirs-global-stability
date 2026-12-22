"""The unproven one-city inequality E >= 0 of SATZ.md, section 7, minimised by random search with local refinement.
python open_inequality.py inside seed    e <= gh, the conjectured range
python open_inequality.py outside seed   e > gh: E < 0 must be found (control)
"""
import sys
import numpy as np

h = lambda r: r - 1 - np.log(r)


def E(p, sh, S):
    al, gh, m, dh, e = p
    r, g, d = al + m + e, gh + m, dh + m
    c, a, y, z = sh
    M, th = a + y, a / (a + y)
    x = S[:, 0]
    s, ep, v, u = (S / np.array(sh)).T
    D, Q, B = dh * z, dh * z + e * a, r * a
    t = th * (ep / v - 1)
    val = (m * (h(1 / s) + c * h(s)) + D * (np.log(s) - u + u / s) + e * a * (np.log(s) - ep + ep / s)
           + Q * M * (1 - 1 / u) * (u - v) + Q * a * (1 - 1 / v) * (v - ep) + B * h(1 + t))
    return val / (B * (h(1 / s) + h(u) + h(v) + h(ep)))


def smallest(p, sh, rng, m=4000, rounds=5):
    e = np.array(sh)
    S = e * np.exp(rng.normal(size=(m, 4)) * rng.choice([1e-2, .1, .5, 1.5, 4], (m, 1)))
    far = rng.random(m) < .5
    S[far] = np.exp(rng.uniform(-14, 0, (far.sum(), 4)) * rng.choice([.1, .3, 1], (far.sum(), 1)))
    S /= S.sum(1, keepdims=True)
    for i in range(rounds + 1):
        with np.errstate(all="ignore"):
            val = np.nan_to_num(E(p, sh, S), nan=1)
        k = np.argsort(val)[:80]
        if i == rounds:
            return val[k[0]]
        T = np.repeat(S[k], 15, 0) * np.exp(rng.normal(size=(1200, 4)) * rng.choice([.5, .1, .03], (1200, 1)))
        S = np.r_[S[k], T / T.sum(1, keepdims=True)]


def main(mode, seed, cases=2000):
    rng = np.random.default_rng(seed)
    n = bad = 0
    low = np.inf
    while n < cases:
        al, gh, m, dh = np.exp(rng.normal(0, 1.8, 4))
        m *= rng.choice([0, 0, 1])
        e = dh * rng.uniform(0, 1)
        if mode == "inside" and rng.random() < .6:            # stress the edge e = gh
            gh = e * rng.choice([1., 1.1, 2])
        if al * e > (m + e) * (dh - e) or (e > gh) == (mode == "inside"):
            continue
        a, y = 1., al / (gh + m)
        z = gh * y / (dh + m)
        c = 1 / (1 + 10**rng.uniform(-3.5, 1))
        q = (1 - c) / (a + y + z)
        val = smallest((al, gh, m, dh, e), (c, a * q, y * q, z * q), rng)
        n += 1
        bad += val < -1e-7
        low = min(low, val)
    print(f"{mode} seed {seed}: {n} parameter sets, E < 0 found in {bad}, smallest E/scale {low:.2g}")


main(sys.argv[1], int(sys.argv[2]))
