"""Condition (e), (e'), (e'') of section 8a (head 8e023f1), written from the text.
Part 1, fractions: what (e) contains, raw rates with births against units, quadratic part of F on the boundary of (e).
Part 2, search: F >= 0 for 0 < Q < 1 with the city exactly on the boundary of (e).
In these units a city is (r, gamma, delta, nu, P) with r > 1, gamma >= 1, (r - 1)(gamma - 1) <= 1; kappa = r + gamma - r gamma.
Usage: extended.py exact | extended.py SEED SECONDS"""
import random
import sys
import time
from fractions import Fraction as Fr

import mpmath as mp
import numpy as np

import unit


def e_exact(de, nu, P, La):
    """(e) without roots; kappa <= gamma and nu <= 1 are checked by the caller"""
    R, A = 1 + P, nu + de
    n = nu * (1 + de) / (A * P)
    B = (1 + n) * P / R
    X = La * La * P / ((1 + de) ** 2 * R)
    d = La * de / (A * R) - de * B
    return X <= 2 - B and (d <= 0 or d * d <= (1 + 2 * n) * (1 - X / 2)), X, B, n


def exact():
    rnd = random.Random(8)
    big = lambda: Fr(rnd.randint(1, 40), rnd.randint(1, 40)) ** rnd.choice([1, 1, 2])
    cnt = {k: [0, 0] for k in ("(d)", "condition of finding 1", "(e')", "(e'')", "CONTROL (e') without second part", "CONTROL (e'') with x* <= 0.9", "B in (0,1], xi < 2 - B under (d)")}
    pd = [0, 0]
    raw_bad = edge = zero = 0
    for _ in range(150000):
        al, de, P = big(), big(), rnd.choice([Fr(1), big()])
        ga, mu = big(), rnd.choice([Fr(0), Fr(0), big() / 10])
        if rnd.random() < .05:
            ga = Fr(0)
        if ga + mu == 0:
            continue
        ka = ga * rnd.choice([0, 0, 1, Fr(rnd.randint(0, 30), 30)])
        if rnd.random() < .15 and al <= ga:
            ka = ga - al                                               # alpha + kappa = gamma exactly
        r0, g0 = al + ka + mu, ga + mu
        G = r0 * g0 / (al + g0)
        nu0 = G * rnd.choice([0, 1, Fr(rnd.randint(1, 50), 50), Fr(1, 200)])   # nu + mu
        if nu0 < mu:
            continue
        nu = nu0 - mu
        # raw forms of section 1
        La0 = de * (ga - ka) / (G * min(r0, g0))
        e1 = La0 <= 1 + de / G and de ** 2 * (G + de) <= 4 * G * (nu + mu) * (nu + mu + de)
        e2 = ga <= al + ka and 1 / (1 + P) <= Fr(1, 2)
        # units
        r, g, d, m = r0 / G, g0 / G, de / G, (nu + mu) / G
        La = d * (g - 1) / min(1, g / r)
        raw_bad += La != La0 or e1 != (La <= 1 + d and d * d * (1 + d) <= 4 * m * (m + d)) or e2 != (r >= g and P >= 1)
        edge += r == g or P == 1
        zero += 0 in (nu, mu, ka)
        ok, X, B, n = e_exact(d, m, P, La)
        R, A = 1 + P, m + d
        for name, cond in (("(d)", La <= 1), ("condition of finding 1", La * La * P <= (1 + d) ** 2 * R and La <= P * A + m * (1 + d)), ("(e')", e1), ("(e'')", e2),
                           ("CONTROL (e') without second part", La <= 1 + d), ("CONTROL (e'') with x* <= 0.9", r >= g and P >= Fr(1, 9))):
            if cond:
                cnt[name][0] += 1
                cnt[name][1] += not ok
        cnt["B in (0,1], xi < 2 - B under (d)"][0] += 1
        cnt["B in (0,1], xi < 2 - B under (d)"][1] += not 0 < B <= 1
        if ok and La > 1:                                              # quadratic part of F, side Q > 0
            l = (1 + d) / (A * P)
            gs = d * d * P / ((1 + d) * R)
            y0, th = 1 - 1 / r, min(Fr(1), g / r)
            a11, a22, a33, a12, a23 = Fr(1, 2) + n, gs * (1 + d), th * th / 2, (-d + gs * (1 - m) * l) / 2, gs * (g - 1) * y0 / 2
            pd[0] += 1
            pd[1] += not (a11 * a22 > a12 ** 2 and a11 * (a22 * a33 - a23 ** 2) - a12 ** 2 * a33 > 0)
    print(f"raw rates with births = units for Lambda, (e'), (e''): mismatches {raw_bad}; {edge} cities with alpha+kappa = gamma or x* = 1/2, {zero} with a zero rate")
    for k, (a, b) in cnt.items():
        print(f"{k:36s} cities {a:6d}  implication fails in {b}")
    print(f"quadratic part of F for Q > 0 in {pd[0]} cities with (e) that violate (d): not positive definite in {pd[1]}")
    for name, q in (("reviewer's city", (Fr(1), Fr(0), Fr(1), Fr(10), Fr(1, 4), Fr(1))),):
        al, ka, ga, de, nu, P = q
        G = (al + ka) * ga / (al + ga)
        print(f"{name}: Gamma = {G}, nu <= Gamma {nu <= G}, (e'') {ga <= al + ka and P >= 1}, (e) {e_exact(de / G, nu / G, P, de * (ga - ka) / (G * min(al + ka, ga)))[0]}")


def lam_max(de, nu, P, m1=1.0, m2=1.0):
    """largest Lambda allowed by (e); m1, m2 > 1 relax the first and the second half"""
    R, A = 1 + P, nu + de
    n = nu * (1 + de) / (A * P)
    B = (1 + n) * P / R
    first = (1 + de) * np.sqrt((2 - B) * R / P)
    lo, hi = np.zeros_like(de), first.copy()
    for _ in range(70):
        t = (lo + hi) / 2
        X = t * t * P / ((1 + de) ** 2 * R)
        ok = t * de / (A * R) <= de * B + np.sqrt((1 + 2 * n) * np.maximum(1 - X / 2, 0))
        lo, hi = np.where(ok, t, lo), np.where(ok, hi, t)
    second = lo                                                        # both halves together
    if m1 > 1:                                                         # only where the first half is the active one
        return np.where(second > first * (1 - 1e-9), first * m1, np.nan)
    if m2 > 1:
        return np.where(second < first * (1 - 1e-6), np.minimum(second * m2, first), np.nan)
    return second


sig = lambda t: 1 / (1 + np.exp(-np.clip(t, -36, 36)))
DIM = 9


def decode(p, m1, m2):
    de, nu, P = np.exp(p[:, 0]), np.where(p[:, 1] < -12, 0, np.exp(-np.abs(p[:, 1]))), np.exp(p[:, 2])
    nu = np.where(p[:, 1] > 12, 1, nu)
    c0 = lam_max(de, nu, P, m1, m2) / de * np.where(p[:, 3] > -1, 1, np.exp(p[:, 3] + 1))
    # (gamma - 1)/theta = c0: either r <= gamma = 1 + c0, or r = c0 gamma/(gamma - 1) >= gamma (needs c0 <= 1)
    t = sig(p[:, 4] * 1.5)
    g1 = 1 + c0
    r1 = 1 + np.minimum(g1 - 1, 1 / c0) * t
    g2 = 1 + c0 * t
    r2 = c0 * g2 / (g2 - 1)
    second = (p[:, 5] > 0) & (c0 <= 1)
    g, r = np.where(second, g2, g1), np.where(second, r2, r1)
    A = nu + de
    l = (1 + de) / (A * P)
    c = dict(ga=g, r=r, al=g * (r - 1), ka=np.maximum(r + g - r * g, 0), de=de, nu=nu, P=P, R=1 + P, l=l, n=nu * l, b=1 + nu * l, zs=(1 + nu * l) / de, a=1 / r, y=(r - 1) / r)
    Q = sig(p[:, 6] * 1.5)
    smax = np.minimum(c["R"], 1 + (1 - Q) / l)
    w = sig(p[:, 7] * 1.5)
    s = np.where(p[:, 8] > 0, 1 + (smax - 1) * w, np.minimum(1, smax) * w)
    return c, s, Q


def ratio(p, tau, m1, m2):
    c, s, Q = decode(p, m1, m2)
    *f, N = unit.parts(c, s, Q, -tau)
    F, S = sum(f), sum(np.abs(q) for q in f)
    ok = (N > 0) & (s > 0) & (s <= c["R"] * (1 + 1e-14)) & np.isfinite(F) & (S > 1e-250) & (c["r"] > 1 + 1e-12)
    return np.where(ok, F / np.where(S > 0, S, 1), 9.0)


def confirm(p, tau, m1, m2):
    mp.mp.dps = 60
    c, s, Q = decode(p[None], m1, m2)
    q = {k: mp.mpf(float(v[0])) for k, v in c.items()}
    r, g, de, nu, P = q["r"], q["ga"], q["de"], q["nu"], q["P"]
    l = (1 + de) / ((nu + de) * P)
    m = dict(al=g * (r - 1), ka=r + g - r * g, ga=g, de=de, nu=nu, P=P, R=1 + P, l=l, n=nu * l, b=1 + nu * l, zs=(1 + nu * l) / de, a=1 / r, y=(r - 1) / r, r=r)
    La = de * (g - 1) / min(mp.mpf(1), g / r)
    return unit.F_mp(m, mp.mpf(float(s[0])), mp.mpf(float(Q[0])), mp.mpf(-float(tau)), mp), La


def search(rng, seconds, m1=1.0, m2=1.0):
    end, best, arg, runs, pts, hits = time.time() + seconds, np.inf, None, 0, 0, 0
    while time.time() < end:
        wide = rng.choice([1.5, 4, 7])
        mean, sd, cur = rng.normal(0, wide / 2, DIM + 1), np.full(DIM + 1, wide), np.inf
        for _ in range(45):
            p = mean + sd * rng.normal(size=(1500, DIM + 1)) * rng.choice([.2, 1, 1, 3], (1500, 1))
            p[:, :3] = np.clip(p[:, :3], -13, 13)
            p[:, 3:] = np.clip(p[:, 3:], -13, 13)
            q = ratio(p[:, :DIM], sig(p[:, DIM]), m1, m2)
            pts += (q < 9).sum()
            i = np.argsort(q)[:60]
            if q[i[0]] < cur:
                cur = q[i[0]]
                if cur < best:
                    best, arg = cur, p[i[0]].copy()
            mean, sd = p[i].mean(0), p[i].std(0) * .9 + 1e-4
        runs += 1
        hits += cur < -1e-9
    return best, arg, runs, pts, hits


if __name__ == "__main__":
    if sys.argv[1] == "exact":
        exact()
    else:
        rng, sec = np.random.default_rng(int(sys.argv[1])), float(sys.argv[2])
        for name, share, m1, m2 in (("(e), mostly on its boundary", .6, 1, 1), ("CONTROL first half of (e) x 2", .1, 2, 1), ("CONTROL first half of (e) x 5", .1, 5, 1),
                                    ("CONTROL second half of (e) x 2", .1, 1, 2), ("CONTROL second half of (e) x 5", .1, 1, 5)):
            b, a, runs, pts, hits = search(rng, sec * share, m1, m2)
            F, La = confirm(a[:DIM], sig(a[DIM]), m1, m2)
            print(f"{name:32s} searches {runs:4d} points {pts:10d}  below zero {hits:4d}  smallest F/size {b: .2e}  60 digits F = {mp.nstr(F, 3)} at Lambda = {mp.nstr(La, 3)}", flush=True)
