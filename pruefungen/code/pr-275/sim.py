"""Own floating-point simulation for PR 275 (no proof).  Many runs in parallel, ages 0-70, n cells a year.

Transitions inside a time step use the pressure at the start of the step; one rate is active per stage.
"""
import numpy as np

n = 10
N = 70 * n
age = (np.arange(N) + 0.5) / n
B = np.where(age < 20, .05, 0) + np.where((age > 21) & (age < 22), 400., 0) + np.where((age > 24) & (age < 44), .05, 0)
g = 8. * (((age > 20) & (age < 21)) | ((age > 23) & (age < 24)))
w = 8. * ((age > 22) & (age < 23))
H = np.where((age > 22) & (age < 23), 1 / 40, 0) + np.where(age > 44, 4 / 26, 0)
eg, ew = np.exp(-g / n), np.exp(-w / n)
JL, JM, JH = 0.028820799308263, 0.32190742906814, 3.825448964219007


def step(s, i, J):
    r = 1 - s - i
    inf = s * -np.expm1(-B * J[:, None] / n)
    rec, los = i * (1 - eg), r * (1 - ew)
    s, i = s - inf + los, i + inf - rec
    s = np.concatenate([np.ones((len(s), 1)), s[:, :-1]], 1)
    i = np.concatenate([np.zeros((len(i), 1)), i[:, :-1]], 1)
    return s, i


def V(i):
    return i @ H / n


def run(s, i, years, rule=lambda t, v: v, track=None):
    for k in range(int(years * n)):
        v = V(i)
        J = rule(k / n, v)
        if track is not None:
            track(k / n, J, v)
        s, i = step(s, i, J)
    return s, i


def eq(J, m=1):
    s, i = np.ones((m, N)), np.zeros((m, N))
    return run(s, i, 71, lambda t, v: np.full(m, J))


def level(v):
    return np.where(abs(v - JH) < .05, "high", np.where(abs(v - JL) < .003, "low", "other"))


def count(v):
    return dict(zip(*[x.tolist() for x in np.unique(level(v), return_counts=True)]))


rng = np.random.default_rng(275)
print("infected share, exact formula per stage versus simulation")
for nm, J in (("low", JL), ("mid", JM), ("high", JH)):
    t = (np.arange(200000) + .5) / 200000
    e8 = np.exp(-8)
    A1 = 1 - np.exp(-J * t)
    x1 = 1 - np.exp(-J)
    P = e8 * x1 + (1 - x1) * (1 - np.exp(-400 * J))
    S = np.exp(-401 * J) + (1 - e8) ** 2 * x1
    Q = e8 * P + S * x1
    parts = [20 * A1.mean(), x1 * np.exp(-8 * t).mean(), (e8 * x1 + (1 - x1) * (1 - np.exp(-400 * J * t))).mean(), P,
             P * np.exp(-8 * t).mean(), 20 * (e8 * P + S * A1).mean(), 26 * Q]
    s, i = eq(J)
    print(f"  {nm:4s} {100*sum(parts)/70:.2f} %   {100*i.mean():.2f} %   V = {V(i)[0]:.5f}")

print("introduction: everybody susceptible except a share infected, level after 700 years")
sh = np.array([1e-8, 1e-6, 1e-4, 1e-3, 1e-2, .02, .03, .05, .1, .3, 1])
_, i = run(np.repeat((1 - sh)[:, None], N, 1), np.repeat(sh[:, None], N, 1), 700)
print("  ", dict(zip(sh.tolist(), level(V(i)).tolist())))

print("200 random starts, one mixture per 7 stages / per 5 years")
for nm, idx in (("stages", np.searchsorted([20, 21, 22, 23, 24, 44], age)), ("5 years", (age // 5).astype(int))):
    for al in (.5, .1):
        q = rng.dirichlet([al] * 3, size=(200, idx.max() + 1))[:, idx]
        _, i = run(q[..., 0], q[..., 1], 700)
        print(f"   {nm}, concentration {al}: {count(V(i))}")

print("Theorem 2: 200 random disturbances with rho just at the limit, largest |J-J*| against rho/(1-q)")
for nm, J, rho, q in (("low", JL, .004, .46), ("high", JH, .4, .41)):
    s0, i0 = eq(J)
    m = 200
    tgt = rng.dirichlet([.1] * 3, size=(m, 14))[:, (age // 5).astype(int)]
    ds, di = tgt[..., 0] - s0, tgt[..., 1] - i0
    dist = .5 * (abs(ds) + abs(di) + abs(ds + di))
    HH = np.array([[H[k + j] if k + j < N else 0 for j in range(N)] for k in range(N)])   # age j at time 0
    r = (dist @ HH.T / n).max(1)
    c = np.minimum(1, rho / r)[:, None]
    worst = np.zeros(m)
    def tr(t, j, v):
        np.maximum(worst, abs(j - J), out=worst)
    _, i = run(s0 + c * ds, i0 + c * di, 300, track=tr)
    print(f"   {nm}: max {worst.max():.5f} <= {rho/(1-q):.5f}; final {count(V(i))}")

print("fixed reduction, start at the high level: level 600 years after the end")
Ds = [20, 30, 40, 50, 60, 80, 100, 120, 150, 200, 300]
s0, i0 = eq(JH)
reds = np.array([.4, .5, .6, .7, .8, .9, .95])
print("        " + "".join(f"{D:>6d}" for D in Ds))
table = []
for D in Ds:
    _, i = run(np.repeat(s0, 7, 0), np.repeat(i0, 7, 0), D + 600, lambda t, v: v * (1 - reds) if t < D else v)
    table.append(level(V(i)))
for k, r in enumerate(reds):
    print(f"   {r:.2f} " + "".join(f"{table[j][k]:>6s}" for j in range(len(Ds))))

print("cap J = min(V, c) for 70 years from the high level: V at the end, lowest V in the 100 years after, level after 700")
caps = np.array([.05, .02, .01, 5e-3, 2.5e-3, 1e-3, 1e-4, 1e-5, 1e-6, 0])
for D in (70,):
    lowest, peak, end = np.full(len(caps), 9.), np.zeros(len(caps)), []
    def tr(t, j, v):
        if t == D:
            end.append(v)
        if D <= t < D + 100:
            np.minimum(lowest, v, out=lowest); np.maximum(peak, v, out=peak)
    _, i = run(np.repeat(s0, len(caps), 0), np.repeat(i0, len(caps), 0), D + 700,
               lambda t, v: np.minimum(v, caps) if t < D else v, tr)
    for c, a, b, p, l, z in zip(caps, end[0], lowest, peak, level(V(i)), V(i)):
        print(f"   c = {c:<8g} V at end {a:.2e}, range afterwards {b:.2e} to {p:.4f}, finally {z:.5f} ({l})")
print("600 random step patterns with J <= 1/20 for 70 years (cap changes every 1 to 10 years)")
for ln in (1, 2, 5, 10):
    m = 150
    pat = np.exp(rng.uniform(np.log(1e-5), np.log(.05), size=(m, 71 // ln + 2)))
    pat[rng.random(pat.shape) < .3] = .05
    peak = np.zeros(m)
    def tr(t, j, v):
        if t >= 70:
            np.maximum(peak, v, out=peak)
    _, i = run(np.repeat(s0, m, 0), np.repeat(i0, m, 0), 570, lambda t, v: np.minimum(v, pat[:, int(t // ln)]) if t < 70 else v, tr)
    print(f"   steps of {ln} years: {count(V(i))}, highest V afterwards {peak.max():.3f}")
