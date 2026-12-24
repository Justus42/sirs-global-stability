"""One city in the original rates: the storage inequality (1) of SATZ.md, evaluated from the model itself.

phi * (Phi / Gamma + L)  must satisfy  U' <= h(1/s) + (1 - 1/s) D + h(j/e)  for every state and every J.
The derivative of Phi uses its gradient (checked by finite differences on a subsample).
Usage: city.py SEED [control]
"""
import sys
import numpy as np
import storage as st
from storage import h

np.seterr(all="ignore")


def rates(rng, n, L=6.0):
    ex = lambda: np.exp(rng.uniform(-L, L, n))
    c = dict(al=ex(), ga=ex(), de=ex(), mu=ex() * np.exp(-rng.uniform(0, 6, n)))
    zero = lambda q: rng.random(n) >= q
    c["ka"] = np.where(rng.random(n) < 0.5, ex(), c["ga"] * rng.random(n)) * zero(0.15)
    c["da"], c["dy"] = ex() * zero(0.3), ex() * zero(0.2)
    vacc = rng.random(n) < 0.6                     # either vaccination or extra deaths of the immune
    c["nu"], c["eta"] = np.where(vacc, ex(), 0), np.where(vacc, 0, ex() * zero(0.4))
    c["J"] = np.ones(n)
    a = 1 / (c["al"] + c["ka"] + c["mu"] + c["da"])
    y = c["al"] * a / (c["ga"] + c["mu"] + c["dy"])
    e = c["de"] + c["mu"] + c["eta"]
    x = np.exp(rng.uniform(-2, 2, n)) * (a + y) * np.exp(rng.uniform(-8, 10, n))
    c["Lam"] = 1 + (c["mu"] + c["nu"]) * x - c["de"] * (c["ka"] * a + c["ga"] * y + c["nu"] * x) / e
    ok = (c["Lam"] > 0) & st.admissible(c) & (c["da"] + c["dy"] + c["eta"] > 0)
    return {k: v[ok] for k, v in c.items()}


def states(rng, p):
    """absolute states, many of them close to the known critical places"""
    n = len(p["l"])
    near = np.exp(-rng.uniform(-1, 8, n))
    sg = lambda: rng.uniform(-1, 1, n)
    s = np.exp(3 * near * sg())
    s = np.where(rng.random(n) < 0.3, 1 + np.exp(rng.uniform(-2, 0.3, n)) / p["l"], s)
    ze = np.exp(3 * near * sg())
    ze = np.where(rng.random(n) < 0.3, np.maximum(1 + np.exp(rng.uniform(-2, 2, n)) * np.sign(sg()) / (1 + p["n"]), 0.01), ze)
    N = np.exp(3 * near * sg())
    N = np.where(rng.random(n) < 0.3, np.exp(-rng.uniform(0, 14, n)), N)
    fix = rng.random(n) < 0.5                      # stay close to S = S*
    Nf = p["Ss"] - p["l"] * s - p["zs"] * ze
    N = np.where(fix & (Nf > 0), Nf, N)
    T = np.where(rng.random(n) < 0.3, 0, np.expm1(4 * near * sg()))
    v = N / (1 + T / p["r"])
    return s, ze, v, T


def excess(p, s, ze, v, T, jfac, f=None):
    """right side minus left side of (1) in time units 1/Gamma, divided by phi; and a scale for rounding"""
    phi_, psi = 1 - p["psi"], p["psi"]
    e = v * (1 + T)
    a, y = e / p["r"], v * (1 - 1 / p["r"])
    N = a + y
    w = st.reserve_weight(T, p)
    j = e * jfac / (1 - w)                         # jfac = 1 is the worst J
    # original absolute state and vector field, time unit 1/Gamma
    u = p["unit"]
    X, Z = s * p["x"], ze * p["z"]
    a0, y0 = a * u / p["pa"], y * u / p["py"]
    J = j * p["J"]
    dx = (p["Lam"] - (p["mu"] + p["nu"]) * X + p["de"] * Z - J) / p["Gam"]
    da = (J - p["r0"] * a0) / p["Gam"]
    dy = (p["al"] * a0 - p["ry"] * y0) / p["Gam"]
    dz = (p["ka"] * a0 + p["ga"] * y0 + p["nu"] * X - p["ez"] * Z) / p["Gam"]
    S = p["l"] * s + N + p["zs"] * ze
    dS = (p["pa"] * dx + p["pa"] * da + p["py"] * dy + p["ret"] * dz) / u
    dzr = p["ret"] * dz / u
    z = p["zs"] * ze
    A, val = st.best_scale(S, z, p)
    g = st.slope(A * ze, p["l"], p["n"]) if f is None else f(A * ze, p["l"], p["n"])
    dPhi = (1 - A) / psi * dS + A * g * dzr
    dL = w / p["r"] * (da / a0 - dy / y0)
    xJ = (dx * p["Gam"] + J) / p["J"]              # (x' + J)/J* = 1 - D
    right = h(1 / s) + (1 - 1 / s) * (1 - xJ) + h(j / e)
    E = right / phi_ - dPhi - dL
    size = abs(h(1 / s)) / phi_ + abs((1 - 1 / s) * (1 - xJ)) / phi_ + h(j / e) / phi_ + abs(dPhi) + abs(dL) + abs(A * g * z * p["dl"])
    return E, size, (S, z, dS, dzr, dPhi, val, A)


def main(seed, control=None):
    rng = np.random.default_rng(seed)
    f = None
    if control == "zero":
        f = lambda ze, l, n: 0 * ze
    if control == "half":
        f = lambda ze, l, n: st.slope(ze, l, n) / 2
    tot = bad = 0
    worst, neg = np.inf, 0
    for _ in range(12):
        c = rates(rng, 400000)
        p = st.reduce_city(c)
        keep = (p["x"] > 0) & (p["k"] <= p["g"]) & np.isfinite(p["l"])
        p = {k: v[keep] for k, v in p.items()}
        # consistency of the reduction
        assert np.nanmax(abs(p["dl"] * p["zs"] + p["m"] * (1 + p["zs"]) - 1 - p["n"]) / (1 + p["n"] + p["dl"] * p["zs"])) < 1e-6
        s, ze, v, T = states(rng, p)
        jf = np.where(rng.random(len(s)) < 0.7, 1, np.exp(rng.normal(0, 1, len(s))))
        E, size, more = excess(p, s, ze, v, T, jf, f)
        good = np.isfinite(E)
        r = np.where(good, E / size, np.inf)
        tot += good.sum()
        bad += (r < -1e-9).sum()
        worst = min(worst, r.min())
        neg += (more[5] < -1e-9 * (1 + p["Ss"] / p["psi"])).sum()
    print(f"seed {seed} {control or 'theorem'}: {tot} states, violated {bad}, smallest value/size {worst:.2e}, Phi < 0: {neg}")
    if control is None:                            # gradient of Phi against finite differences
        S, z, dS, dzr, dPhi, val, A = more
        ok = (p["psi"] > 1e-3) & (S < 1e6) & (S / z < 1e4)
        rate = np.maximum(abs(dS) / S, abs(dzr) / z)
        eps = 1e-6 / rate                          # step with relative change 1e-6
        up = st.best_scale(S + eps * dS, z + eps * dzr, p)[1]
        dn = st.best_scale(S - eps * dS, z - eps * dzr, p)[1]
        err = abs((up - dn) / (2 * eps) - dPhi) / rate / (S / p["psi"])
        print(f"  gradient check: {ok.sum()} states, error relative to S/psi: median {np.nanmedian(err[ok]):.0e}, 99.9 % quantile {np.nanquantile(err[ok], .999):.0e}")


if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else None)
