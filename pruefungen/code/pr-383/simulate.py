"""Reviewer check (PR 383): (1) the waves of Satz 2 as true trajectories of the initial value problem,
(2) Lemma 6 on random data, (3) Satz 7 (saturating g) in random networks. Own time stepping, no code of the author."""
import contextlib, io
import numpy as np
from scipy.special import gammaincc
from waves import wave

def cells(fun, dt, n):  # cell integrals, 5-point Gauss
    x, w = np.polynomial.legendre.leggauss(5)
    s = (np.arange(n)[:, None] + (x + 1) / 2) * dt
    return fun(s) @ w * dt / 2

print("1. Waves of Satz 2 followed in time (gamma 3, 20% first harmonic): sup distance to the wave / J* (grows by a phase drift of the discretisation; the range of J is what matters)")
for frac in (.5, .97):
    with contextlib.redirect_stdout(io.StringIO()):
        W = wave("gamma 3", frac, amp=.2)
    w, R0, Fs, e, d, h, c = (W[k] for k in ("w", "R0", "Fs", "e", "d", "h", "c"))
    per = 2 * np.pi / w; n = np.arange(len(c)); Js = Fs / R0
    N = 192
    for m in (400, 800):
        dt = per / m
        Lh = int(8 / dt); J = np.zeros(Lh + 12 * m)
        t = (np.arange(len(J)) - Lh + .5) * dt          # J on cell midpoints
        true = Js * (1 + (c[:, None] * np.exp(1j * w * n[:, None] * t[None, :])).real.T @ np.r_[1., 2 * np.ones(len(c) - 1)] / N)
        J[:Lh] = true[:Lh]
        # S and F at midpoints: kernel integrated over cells centred at multiples of dt
        P = lambda s: gammaincc(3, 3 * np.maximum(s, 0)) * (s >= 0)
        bmp = lambda s: np.where((s > 0) & (s < h), (1 - np.cos(2 * np.pi * s / h)) / h, 0)
        lam = lambda s: R0 * ((1 - e) * bmp(s) + e * bmp(s - d))
        fine = 200; q = (np.arange(fine) + .5) / fine - .5
        k = np.arange(Lh)
        Pk = P((k[:, None] + q) * dt).mean(1) * dt; lk = lam((k[:, None] + q) * dt).mean(1) * dt
        for i in range(Lh, len(J)):
            past = J[i - 1:i - Lh:-1]
            a = 1 - Pk[1:] @ past; b = lk[1:] @ past; x = b * a
            for _ in range(60):
                x = (a - Pk[0] * x) * (b + lk[0] * x)
            J[i] = x
        dev = abs(J - true) / Js
        print(f"  R0={R0:.4f} steps/period {m}: after 1,3,6,12 periods", *(f"{dev[Lh+(p-1)*m:Lh+p*m].max():.1e}" for p in (1, 3, 6, 12)),
              f" J/J* in last period {J[-m:].min()/Js:.3f}..{J[-m:].max()/Js:.3f}")

rng = np.random.default_rng(7)
def random_g():
    kind = rng.integers(0, 6); a = 10**rng.uniform(-1, 1.5); s = 10**rng.uniform(-.5, .5)
    f = [lambda x: s * np.minimum(x, 1 / a), lambda x: s * x / (1 + a * x), lambda x: s * (1 - np.exp(-a * x)) / a,
         lambda x: s * np.log1p(a * x) / a, lambda x: s * x, lambda x: s * np.minimum(x, (x + 1 / a) / 2)][kind]
    return ["plateau", "x/(1+ax)", "1-exp", "log", "linear", "kink"][kind], f, s
Q = lambda x: np.log(x.mean()) - np.log(x).mean()
worst = -9
for _ in range(200000):
    x = np.exp(rng.normal(0, rng.uniform(.01, 3), rng.integers(2, 12)))
    g = random_g()[1]
    worst = max(worst, Q(g(x)) - Q(x))
print(f"2. Lemma 6: max Q(g(F)) - Q(F) over 200000 random samples = {worst:.1e}")

print("3. Satz 7: networks, start tiny (1e-6) or large (0.7); sup |J/J*-1| in the last 10% of the time")
dt = .02
def law():
    k = rng.integers(0, 4); T = rng.uniform(.6, 2)
    if k == 0:
        a = rng.uniform(1, 2); return f"gamma {a:.2f}", lambda s: gammaincc(a, a * s / T)
    if k == 1:
        c, q = 1 / (T * (u := rng.uniform(.1, .45))), 1 / (T * (1 - u)); return "Exp+Exp", lambda s: (c * np.exp(-q * s) - q * np.exp(-c * s)) / (c - q)
    if k == 2:
        u = rng.uniform(.1, .9); return "mixture", lambda s: u * np.exp(-3 * s / T) + (1 - u) * np.exp(-s / T)
    return "Weibull .7", lambda s: np.exp(-(s / T)**.7)
def run(laws, gs, lam, R, start, tmax, nk):
    m = len(gs); Pk = np.array([cells(P, dt, nk) for _, P in laws]); L = np.array([[cells(lam[i][j], dt, nk) for j in range(m)] for i in range(m)])
    L *= (R / L.sum(2))[:, :, None]
    N = int(tmax / dt); J = np.zeros((m, N + nk))
    s0 = start; Ps = np.array([P(np.arange(N) * dt) for _, P in laws])
    F0 = s0 * np.exp(-np.arange(N) * dt * 3)
    x = np.ones(m) * .1
    for _ in range(20000):
        G = np.array([g[1](v) for g, v in zip(gs, R @ x)]); x = G / (1 + Pk.sum(1) * G)
    for i in range(N):
        past = J[:, i + nk - 1:(i - 1 if i else None):-1][:, :nk]
        S = 1 - s0 * Ps[:, i] - (Pk * past).sum(1)
        F = F0[i] + np.einsum('ijk,jk->i', L, past)
        J[:, i + nk] = S * np.array([g[1](v) for g, v in zip(gs, F)])
    J = J[:, nk:]; tail = J[:, int(.9 * N):]
    return abs(tail / x[:, None] - 1).max(), x
bad = 0
for trial in range(24):
    m = int(rng.integers(1, 4)); laws = [law() for _ in range(m)]; gs = [random_g() for _ in range(m)]
    lam = []
    for i in range(m):
        row = []
        for j in range(m):
            c0, wd = rng.uniform(.05, 1.5), rng.uniform(.05, .3); P = laws[j][1]
            row.append(lambda s, c0=c0, wd=wd, P=P: P(s) * np.exp(-((s - c0) / wd)**2 / 2))
        lam.append(row)
    R = rng.uniform(.05, 1, (m, m)); K = np.array([g[2] for g in gs])[:, None] * R
    R0 = rng.uniform(1.5, 12); R *= R0 / max(abs(np.linalg.eigvals(K)))
    out = [run(laws, gs, lam, R, s, 160, 1000) for s in (1e-6, .7)]
    bad += max(o[0] for o in out) > 1e-3
    print(f"  {trial:2d} R0={R0:5.2f} g=[{', '.join(g[0] for g in gs)}] zeta=[{', '.join(l[0] for l in laws)}] dev tiny {out[0][0]:.1e} large {out[1][0]:.1e}")
print("  runs not settled:", bad)
fix = [("fixed", lambda s: (s < 1.) * 1.)]
g = [("x/(1+.05x)", lambda x: x / (1 + .05 * x), 1.)]
o = run(fix, g, [[lambda s: (s < .15) * 1.]], np.array([[4.]]), .3, 160, 100)
print(f"  control, fixed protection (condition (b) violated), g = x/(1+.05x), R0=4: dev {o[0]:.2f}  (must not settle)")
