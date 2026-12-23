"""Does vaccination switch waves on, or are they there without it?  Long runs from many different starts
(a hint, not evidence).  One city, K equal stages of protection with total mean T, the same after infection and
vaccination, susceptibles vaccinated at rate p.  State: log i, r_1..r_K; s = 1 - i - sum r."""
import sys
from multiprocessing import Pool
import numpy as np
from scipy.integrate import solve_ivp


def rhs(t, u, R0, q, p):
    i = np.exp(u[0]); s = 1 - i - u[1:].sum()
    d = np.empty_like(u)
    d[0] = R0 * s - 1; d[1] = i + p * s - q * u[1]; d[2:] = q * (u[1:-1] - u[2:])
    return d


def jac(t, u, R0, q, p):
    n = len(u); i = np.exp(u[0]); J = np.zeros((n, n))
    J[0, 0] = -R0 * i; J[0, 1:] = -R0
    J[1, 0] = i - p * i; J[1, 1:] = -p; J[1, 1] -= q
    k = np.arange(2, n); J[k, k - 1] = q; J[k, k] = -q
    return J


def equilibrium(R0, T, p):
    return (1 - (1 + p * T) / R0) / (1 + T)


def run(R0, T, K, p, u, chunk=60, chunks=40):
    """Integrate in chunks of 60 T until calm, or until two chunks show the same wave.
    Returns kind, mean, peak, trough, period, last state."""
    old = None
    for c in range(chunks):
        t = np.linspace(0, chunk * T, 60 * chunk + 1)
        q = solve_ivp(rhs, (0, t[-1]), u, method="LSODA", jac=jac, rtol=1e-8, atol=1e-11, args=(R0, K / T, p), t_eval=t)
        assert q.success
        u = q.y[:, -1]; v = q.y[0, len(t) // 2:]; amp = np.ptp(v)
        if amp < .02:
            return "calm", np.exp(v).mean(), np.exp(v.max()), np.exp(v.min()), np.nan, u
        if old is not None and abs(amp - old) < 1e-3 * amp:
            j = np.where((v[1:-1] > v[:-2]) & (v[1:-1] >= v[2:]) & (v[1:-1] > v.max() - .7))[0]
            return "WAVES", np.exp(v).mean(), np.exp(v.max()), np.exp(v.min()), np.diff(j).mean() * (t[1] - t[0]), u
        old = amp
    return "undecided", np.exp(v).mean(), np.exp(v.max()), np.exp(v.min()), np.nan, u


def outbreak(K, i=1e-4, immune=0.0):
    """immune: share spread evenly over the stages"""
    return np.r_[np.log(i), np.full(K, immune / K)]


def many_starts(R0, T, K, p, n, seed):
    r = np.random.default_rng(seed); out = []
    for i in (1e-8, 1e-6, 1e-4, 1e-2, .1, .5):            # nobody / part of the population protected
        for m in (0, .3, .6): 
            if i + m < 1: out.append(outbreak(K, i, m))
    for i in (1e-6, 1e-3):                                 # everybody protected in one stage
        for st in (0, K // 2, K - 1):
            for m in (.5, .9):
                u = outbreak(K, i); u[1 + st] = m; out.append(u)
    while len(out) < n:                                    # random infected share, random uneven protection
        w = r.dirichlet(np.full(K, 10**r.uniform(-1.3, 1)))
        out.append(np.r_[r.uniform(np.log(1e-9), np.log(.05)), r.uniform(0, .94) * w])
    return out


def one(a):
    return run(*a)[:5]


def summary(name, R0, T, K, p, res):
    n = {k: sum(x[0] == k for x in res) for k in ("calm", "WAVES", "undecided")}
    line = f"{name} R0={R0} T={T} K={K} p={p:.5f} equilibrium {100*equilibrium(R0,T,p):.3f} % | {len(res)} starts: calm {n['calm']}, waves {n['WAVES']}, undecided {n['undecided']}"
    w = [x for x in res if x[0] == "WAVES"]
    if w:
        g = lambda j, f: 100 * f(x[j] for x in w)
        line += f" | peaks {g(2,min):.3f} to {g(2,max):.3f} %, troughs {g(3,min):.1e} to {g(3,max):.1e} %, mean {g(1,min):.3f} to {g(1,max):.3f} %, period {min(x[4] for x in w):.1f} to {max(x[4] for x in w):.1f}"
    print(line, flush=True)


if __name__ == "__main__":
    with Pool(4) as P:
        print("1. Replacement example, many starts")
        for p in (0, 1 / 43, 1 / 28):
            us = many_starts(3, 52, 16, p, 200, 1)
            summary("", 3, 52, 16, p, P.map(one, [(3, 52, 16, p, u) for u in us], 1))
        print("2. Waves with p = 1/43, then vaccination lowered step by step: where does the wave end?")
        u = run(3, 52, 16, 1 / 43, outbreak(16))[5]
        for f in np.arange(1, -.01, -.05):
            k, m, a, b, T, u = run(3, 52, 16, max(f, 0) / 43, u)
            print(f"   p = {max(f,0):.2f}/43: {k}, peak {100*a:.3f} %, trough {100*b:.1e} %")
            if k == "calm": break
        print("   vaccination stopped at 24 phases of the wave:")
        u = run(3, 52, 16, 1 / 43, outbreak(16))[5]; us = []
        for _ in range(24):
            us.append(u); u = solve_ivp(rhs, (0, 65 / 24), u, method="LSODA", rtol=1e-9, atol=1e-12, args=(3, 16 / 52, 1 / 43)).y[:, -1]
        summary("  ", 3, 52, 16, 0, P.map(one, [(3, 52, 16, 0, u) for u in us], 1))
        print("3. The first example (R0 = 2, 10 stages, mean 50) and the former figure")
        for R0, T, K, ps in ((2, 50, 10, (0, 1 / 200, 9 / 500)), (2, 52, 9, (0, .3 / 52, .6 / 52, .9 / 52))):
            for p in ps:
                us = many_starts(R0, T, K, p, 60, 2)
                near = outbreak(K); i = equilibrium(R0, T, p); near[:] = np.r_[np.log(i) + .1, np.full(K, T / K * (i + p / R0))]
                summary("  near equilibrium:", R0, T, K, p, [one((R0, T, K, p, near))])
                summary("  many:", R0, T, K, p, P.map(one, [(R0, T, K, p, u) for u in us], 1))
        print("4. The two grid cases of cases.py without waves in 12 starts, no vaccination, 150 starts")
        for T in (52, 380):
            us = many_starts(8.2, T, 100, 0, 150, 3)
            summary("  ", 8.2, T, 100, 0, P.map(one, [(8.2, T, 100, 0, u) for u in us], 1))
