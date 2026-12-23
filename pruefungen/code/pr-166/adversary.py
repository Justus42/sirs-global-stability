"""Adversarial search for a violation of F >= 0 (SATZ.md (4)) and of the two intermediate bounds, one city, delta > 0.

Written independently of the author's programs.  Random starts are pushed downhill in F/scale by a random
search over rates AND states at once; the worst points are re-evaluated with 60 digits.
States close to y = 0 (T up to e^30), a = 0 (T close to -1), z = 0, N = 0, x = 1 are inside the box.
Usage: adversary.py SEED"""
import sys
import numpy as np
import mpmath as mp

np.seterr(all="ignore")
mp.mp.dps = 60
CH, IT = 60_000, 350
# coordinates: ln(r-1), logit kappa, ln delta, ln nu, ln P, sign/size of Q, s, T
LOW = np.array([-12, -25, -12, -12, -14, -30, -30, -30.0])
HIGH = -LOW


def sig(x):
    return 1 / (1 + np.exp(-x))


def h1(d):
    return np.where(np.abs(d) < 1e-3, d * d * (1 / 2 - d / 3 + d * d / 4 - d**3 / 5), d - np.log1p(d))


def decode(c, mode):
    """rates (Gamma = 1, a* + y* = 1) and state from the coordinates"""
    lr, lk, ld, ln_, lP, cq, cs, ct = c.T
    r = 1 + np.exp(lr)
    ka = sig(lk)
    ka = np.where(lk < -24, 0, np.where(lk > 24, 1, ka))
    if mode == "kappa > gamma":
        ka = 1 + (r - 1) * sig(lk / 3)
    ga = (r - ka) / (r - 1)
    de, nu, P = np.exp(ld), np.exp(ln_), np.exp(lP)
    nu = np.where(ln_ < -11.9, 0, nu)
    nu = np.where(np.abs(ln_) < 0.05, 1, nu)
    l = (1 + de) / ((nu + de) * P)
    zs = (1 + nu * l) / de
    T = np.where(ct < 0, -sig(-ct - 8), np.exp(ct))
    T = np.where((ct < 0) & (ct > -1), -np.exp(-30 * (1 + ct)), T)     # small negative T
    # u in (-1, umax), signed and log-like near 0; Q in (-z*, 1 - l u)
    umax = np.where(cq > 0, np.minimum(P, 1 / l), P)
    u = np.where(cs < 0, -np.exp(np.minimum(cs, -1e-12)) * 1.0, umax * np.exp(-cs))
    u = np.where(cs < -15, -1 + np.exp((cs + 15)), u)
    top = np.minimum(1 - l * u, 1e300)
    Q = np.where(cq > 0, top * sig(cq - 15), -zs * sig(-cq - 15))
    return r, ka, ga, de, nu, P, u, Q, T


def value(d, change=None, which="F"):
    r, ka, ga, de, nu, P, u, Q, T = d
    H, R = (nu + de) / (1 + de), 1 + P
    l = 1 / (H * P)
    n, p, s = nu * l, P / R, 1 + u
    zs = (1 + n) / de
    q = de * Q
    N, D = 1 - l * u - Q, n * u - q
    v = N / (1 + T / r)
    g = np.where(Q > 0, np.where(nu <= 1, H * p * q / (1 + q), Q / (zs + Q)),
                 np.where((nu <= 1) & (q > -1), (1 + n) / (l * R), 1.0) * Q / (zs + Q))
    if change == "half g":
        g = np.where(Q > 0, g / 2, g)
    if change == "double g":
        g = np.where(Q > 0, g * 2, g)
    if change == "c = 1 for Q < 0":
        g = np.where(Q < 0, Q / (zs + Q), g)
    th = ga / r
    if change == "old theta":
        th = np.minimum(1, th)
    t, eps = th * T, 1 / (2 + l + zs)
    base = [h1(-u / s), u / s * D]
    if which == "F":
        res = np.where(t >= -1 + eps, h1(np.maximum(t, -1 + eps)), h1(-1 + eps) - (1 - eps) / eps * (t + 1 - eps))
        parts = base + [-g * (N - 1 + D), g * (1 - ka) * v * T / r, res]
    elif which == "bound":      # Psi of (5) for Q > 0, E of [L] (3) for Q < 0
        gN = np.abs(g) * N
        parts = base + [np.where(Q > 0, g * (1 - D - N), g * (1 - D)), np.where(Q > 0, -h1(gN), np.log1p(gN))]
    good = (N > 0) & (s > 0) & (u <= P) & (zs + Q > 0) & (ga > 0)
    f, scale = sum(parts), sum(np.abs(x) for x in parts)
    good &= np.isfinite(f) & (scale > 1e-22) & (scale < 1e200)
    return np.where(good, f / np.where(good, scale, 1), 9.0), good


def exact(d, which="F"):
    """the same with 60 digits, from the rates as given; returns F/scale"""
    r, ka, ga, de, nu, P, u, Q, T = (mp.mpf(float(x)) for x in d)
    ga = (r - ka) / (r - 1)
    H, R = (nu + de) / (1 + de), 1 + P
    l = 1 / (H * P)
    n, p, s = nu * l, P / R, 1 + u
    zs, q = (1 + n) / de, de * Q
    N, D = 1 - l * u - Q, n * u - q
    if N <= 0 or s <= 0 or zs + Q <= 0:
        return None
    v = N / (1 + T / r)
    h = lambda x: x - 1 - mp.log(x)
    if Q > 0:
        g = H * p * q / (1 + q) if nu <= 1 else Q / (zs + Q)
    else:
        g = ((1 + n) / (l * R) if nu <= 1 and q > -1 else 1) * Q / (zs + Q)
    t, eps = ga / r * T, 1 / (2 + l + zs)
    base = [h(1 / s), u / s * D]
    if which == "F":
        res = h(1 + t) if t >= -1 + eps else h(eps) - (1 - eps) / eps * (t + 1 - eps)
        parts = base + [-g * (N - 1 + D), g * (1 - ka) * v * T / r, res]
    else:
        gN = abs(g) * N
        parts = base + ([g * (1 - D - N), -(gN - mp.log(1 + gN))] if Q > 0 else [g * (1 - D), mp.log(1 + gN)])
    return sum(parts) / sum(abs(x) for x in parts)


def attack(seed, mode="kappa <= gamma", change=None, which="F", side=0):
    rng = np.random.default_rng(seed)
    c = rng.uniform(LOW, HIGH, (CH, 8))
    if side:
        c[:, 5] = side * np.abs(c[:, 5])
    f, good = value(decode(c, mode), change, which)
    seen, neg = good.sum(), (good & (f < -1e-9)).sum()
    for it in range(IT):
        size = np.exp(rng.uniform(-7, 1.5, (CH, 1)))
        move = rng.normal(size=(CH, 8)) * size * (rng.random((CH, 8)) < 0.5)
        c2 = np.clip(c + move, LOW, HIGH)
        if side:
            c2[:, 5] = side * np.abs(c2[:, 5])
        f2, good = value(decode(c2, mode), change, which)
        seen += good.sum()
        neg += (good & (f2 < -1e-9)).sum()
        better = f2 < f
        c[better], f[better] = c2[better], f2[better]
    return c, f, seen, neg


if __name__ == "__main__":
    seed = int(sys.argv[1])
    print("claim (violations are not expected)")
    for which in ("F", "bound"):
        for side in (1, -1):
            c, f, seen, neg = attack(seed, which=which, side=side)
            order = np.argsort(f)[:300]
            d = decode(c, "kappa <= gamma")
            ex = [exact([x[i] for x in d], which) for i in order]
            ex = [x for x in ex if x is not None]
            print(f"  {which:5s} Q {'>' if side > 0 else '<'} 0: states {seen:9d}  below -1e-9: {neg}  smallest ratio {f.min():.1e}"
                  f"  worst 300 with 60 digits: smallest {mp.nstr(min(ex), 3)}, negative {sum(x < 0 for x in ex)} of {len(ex)}", flush=True)
    print("controls (violations expected)")
    for mode, change, side in (("kappa <= gamma", "half g", 1), ("kappa <= gamma", "double g", 1), ("kappa <= gamma", "old theta", 1),
                               ("kappa <= gamma", "c = 1 for Q < 0", -1), ("kappa > gamma", None, 0)):
        c, f, seen, neg = attack(seed + 50, mode, change, "F", side)
        print(f"  {mode:15s} {change or 'same function':16s} states {seen:9d}  violated {neg}  final chains violated {(f < -1e-9).sum()} of {CH}", flush=True)
