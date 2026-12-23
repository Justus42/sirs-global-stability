"""Tries to make F negative.  Rates and state are searched together (cross-entropy / random restarts), many cities on the
boundary of (d).  Measure: F / (sum of the absolute values of its four terms).  Hits are recomputed with 60 digits.
Usage: attack.py SEED SECONDS"""
import sys
import time

import mpmath as mp
import numpy as np

import unit

mp.mp.dps = 60
rng = np.random.default_rng(int(sys.argv[1]))
BUDGET = float(sys.argv[2])
sig = lambda t: 1 / (1 + np.exp(-np.clip(t, -36, 36)))
DIM = 10


def decode(p, region, regime, relax):
    """p: (m, DIM) real numbers -> city under (d) (relaxed by a factor), state in the wanted region of Q"""
    al, P = np.exp(p[:, 0]), np.exp(p[:, 1])
    ka = sig(p[:, 2] * 2)                                             # kappa / gamma, gamma = 1 before scaling
    ka = np.where(p[:, 2] < -6, 0, np.where(p[:, 2] > 6, 1, ka))
    G = (al + ka) / (al + 1)
    if regime == "slow":
        nu = G * np.where(p[:, 3] < -9, 0, np.exp(-np.abs(p[:, 3])))
    else:
        nu = G * np.exp(np.abs(p[:, 3])) * (1 + 1e-9)
    top = G * np.minimum(al + ka, 1) / np.maximum(1 - ka, 1e-30)
    if regime == "fast":
        top = np.minimum(top, G)
    free = region in ("low", "mid") and relax == 1                     # Q < 0: the text claims every delta
    de = np.exp(p[:, 4]) if free else np.minimum(top, G * 1e6) * relax * np.where(p[:, 4] > 0, 1, np.exp(p[:, 4]))
    c = unit.constants(al, ka, np.ones_like(al), de, nu, P)
    if region == "high":
        Q = sig(p[:, 5] * 2)
    elif region == "mid":                                              # -1/delta < Q < 0
        Q = -np.minimum(1 / c["de"], c["zs"]) * sig(p[:, 5] * 2)
    else:
        Q = -c["zs"] * sig(p[:, 5] * 2)
    smax = np.minimum(c["R"], 1 + (1 - Q) / c["l"])
    up = 1 + (smax - 1) * sig(p[:, 6] * 2)
    dn = np.minimum(1, smax) * sig(p[:, 6] * 2)
    s = np.where(p[:, 7] > 0, up, dn)
    T = np.where(p[:, 8] > 0, np.exp(p[:, 9]), -sig(p[:, 9]))
    return c, s, Q, T


def ratio(p, region, regime, relax, weaken):
    c, s, Q, T = decode(p, region, regime, relax)
    g = None
    if weaken == "slope*2":
        g = 2 * unit.slope(c, Q)
    if weaken == "slope/2":
        g = unit.slope(c, Q) / 2
    if weaken == "c=1":
        g = np.where(Q < 0, Q / (c["zs"] + Q), unit.slope(c, Q))
    *f, N = unit.parts(c, s, Q, T, g, .5 if weaken == "reserve" else 1.0)
    F, S = sum(f), sum(np.abs(q) for q in f)
    ok = (N > 0) & (s > 0) & (s <= c["R"] * (1 + 1e-14)) & (c["zs"] + Q > 0) & np.isfinite(F) & (S > 1e-250)
    return np.where(ok, F / np.where(S > 0, S, 1), 9.0)


def exact(p, region, regime, relax):
    """recompute one float point with 60 digits (state and raw rates taken as given)"""
    c, s, Q, T = (dict((k, float(np.atleast_1d(v)[0])) for k, v in q.items()) if isinstance(q, dict) else mp.mpf(float(q[0]))
                  for q in decode(p[None], region, regime, relax))
    q = {k: mp.mpf(v) for k, v in c.items()}
    G = (q["al"] + q["ka"]) * q["ga"] / (q["al"] + q["ga"])
    al, ka, ga, de, nu, P = q["al"] / G, q["ka"] / G, q["ga"] / G, q["de"] / G, q["nu"] / G, q["P"]
    l = (1 + de) / ((nu + de) * P)
    m = dict(al=al, ka=ka, ga=ga, de=de, nu=nu, P=P, R=1 + P, l=l, n=nu * l, b=1 + nu * l, zs=(1 + nu * l) / de,
             a=ga / (al + ga), y=al / (al + ga), r=al + ka)
    return unit.F_mp(m, s, Q, T, mp)


def search(region, regime, relax=1.0, weaken=None, seconds=10.0):
    end, best, arg, runs, evals, hits = time.time() + seconds, np.inf, None, 0, 0, 0
    while time.time() < end:
        wide = rng.choice([1.5, 4, 8])
        mean, sd = rng.normal(0, wide / 2, DIM), np.full(DIM, wide)
        cur = np.inf
        for _ in range(60):
            p = mean + sd * rng.normal(size=(1500, DIM)) * rng.choice([.2, 1, 1, 3], (1500, 1))
            p[:, :2], p[:, 3:5] = np.clip(p[:, :2], -14, 14), np.clip(p[:, 3:5], -14, 14)
            p[:, [2, 5, 6]] = np.clip(p[:, [2, 5, 6]], -11, 11)
            p[:, 9] = np.clip(p[:, 9], -14, 14)
            q = ratio(p, region, regime, relax, weaken)
            evals += len(q)
            i = np.argsort(q)[:60]
            if q[i[0]] < cur:
                cur = q[i[0]]
                if cur < best:
                    best, arg = cur, p[i[0]].copy()
            mean, sd = p[i].mean(0), p[i].std(0) * .9 + 1e-4
        runs += 1
        hits += cur < -1e-9
    return best, arg, runs, evals, hits


if __name__ == "__main__":
    # sanity: float formula against 60 digits at random points
    worst = 0
    for region, regime in (("high", "slow"), ("high", "fast"), ("mid", "slow"), ("low", "slow"), ("low", "fast")):
        p = rng.normal(0, 2, (300, DIM))
        q = ratio(p, region, regime, 1.0, None)
        c, s, Q, T = decode(p, region, regime, 1.0)
        for i in np.flatnonzero(q < 9)[:60]:
            f = unit.parts({k: np.atleast_1d(v)[i:i + 1] for k, v in c.items()}, s[i:i + 1], Q[i:i + 1], T[i:i + 1])[:4]
            worst = max(worst, abs(float(exact(p[i], region, regime, 1.0)) - float(sum(f)[0])) / float(sum(np.abs(f))[0]))
    print(f"float against 60 digits: largest relative difference {worst:.1e}")
    jobs = [("high", "slow", 1.0, None), ("high", "fast", 1.0, None), ("mid", "slow", 1.0, None), ("low", "slow", 1.0, None), ("low", "fast", 1.0, None)]
    ctrl = [("high", "slow", 3.0, None), ("high", "slow", 10.0, None), ("high", "fast", 10.0, None), ("high", "slow", 1.0, "slope*2"), ("mid", "slow", 1.0, "slope*2"),
            ("mid", "slow", 1.0, "c=1"), ("mid", "slow", 1.0, "slope/2"), ("high", "slow", 1.0, "reserve"), ("mid", "slow", 1.0, "reserve")]
    for j, (region, regime, relax, weaken) in enumerate(jobs + ctrl):
        sec = BUDGET / 8 if j < len(jobs) else BUDGET / 24
        b, a, runs, ev, hits = search(region, regime, relax, weaken, sec)
        tag = "        " if j < len(jobs) else "CONTROL "
        name = f"{tag}Q {region:4s} nu {regime:4s} (d) x {relax:<4g} {weaken or ''}"
        ex = f"60 digits F = {mp.nstr(exact(a, region, regime, relax), 3)}" if weaken is None else ""
        print(f"{name:48s} searches {runs:4d} points {ev:10d}  below zero {hits:4d}  smallest F/size {b: .2e}  {ex}", flush=True)
