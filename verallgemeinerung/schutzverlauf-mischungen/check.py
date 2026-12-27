"""Floating point checks for SATZ.md (hints, not proofs). Time unit: mean infectious period = 1.
Class g: protection Exp(g) with weight w; g = inf means no protection. tau = 1+1/g, T = sum w tau, v = y/y*, u_g = moving average of v.

A  identity (4) at random points
B  right-hand side of (4) at random admissible points for the four pairs (R0 bound, Lambda); control: much larger Lambda
C  whole chain on random periodic J: <ln(S/rho)> = <right-hand side of (4)>, and >= 0 when rho >= 1/3
"""
import numpy as np
rng = np.random.default_rng(1)
a = lambda x: x - 1 - np.log(x)
b = lambda x: x * np.log(x) - x + 1

def mixture(n=None):
    n = n or rng.integers(1, 5)
    w = rng.dirichlet(np.full(n, .6)); w = np.maximum(w, 1e-9); w /= w.sum()
    ig = np.exp(rng.uniform(-3, 7, n))              # 1/gamma
    if rng.random() < .3: ig[0] = 0.                # share without protection
    return w, ig

def rhs(w, ig, beta, u, v):
    """right-hand side of (4); u has shape (points, classes)"""
    ub = u @ w; s = 1 + beta * ((1 - v) + ((1 - u) * ig) @ w)
    return ub * (s - 1) ** 2 / s - a(s) + beta * (v[:, None] * a(u) + b(u) + ig * (u - 1) ** 2) @ w, s, ub

def states(w, ig, beta, n):
    """random positive states with s > 0 (class without protection has u = v)"""
    k = len(w); m = rng.random(n)
    u = np.exp(rng.normal(0, 1, (n, k)) * np.where(m < .5, .4, 2.)[:, None]); v = np.exp(rng.normal(0, 1, n) * np.where(m < .5, .4, 2.))
    c = m > .75                                     # few infected now, s near 0 or 1
    v[c] *= rng.random(c.sum()) ** 3
    if (ig == 0).any(): u[:, ig == 0] = v[:, None]
    s = 1 + beta * ((1 - v) + ((1 - u) * ig) @ w); ok = s > 1e-9
    return u[ok], v[ok]

# A
worst = 0
for _ in range(300):
    w, ig = mixture(); T = w @ (1 + ig); beta = np.exp(rng.uniform(-4, 2)) / T
    u, v = states(w, ig, beta, 300)
    if len(v) == 0: continue
    R, s, ub = rhs(w, ig, beta, u, v); G = ((u - 1) * ig) @ w
    N = beta * ((np.log(u) + ig * (u - 1)) * (v[:, None] - u)) @ w - beta * G * (v - ub)
    L = np.log(s) - ub * (1 - 1 / s) - N
    worst = max(worst, np.max(np.abs(L - R) / (1 + abs(R) + abs(N) + ub / s)))
print('A identity (4), largest relative error: %.1e' % worst)

# B
def minimum(X, lam, trials, below=False):
    low, cnt, neg = np.inf, 0, 0
    for _ in range(trials):
        w, ig = mixture()
        if below:                                   # control: one rare, very long class
            p = np.exp(rng.uniform(np.log(.002), np.log(.1))); w = np.array([1 - p, p]); ig = np.array([rng.choice([0., .1, 1.]), np.exp(rng.uniform(4, 8))])
        T = w @ (1 + ig)
        if (1 + ig).max() > lam * T: continue
        beta = X * (1 if below else rng.random() ** .3) / T; u, v = states(w, ig, beta, 400 if not below else 4000)
        if below and len(v):                        # rare class well above, the others well below equilibrium
            u = np.exp(rng.uniform(np.log(1e-3), 0, u.shape)); u[:, 1] = 1 + rng.random(len(u)); v = np.exp(rng.uniform(np.log(1e-3), 0, len(u)))
            if ig[0] == 0: u[:, 0] = v
            s = 1 + beta * ((1 - v) + ((1 - u) * ig) @ w); u, v = u[s > 1e-9], v[s > 1e-9]
        if len(v) == 0: continue
        R, s, ub = rhs(w, ig, beta, u, v); R = R / ((s - 1) ** 2 + 1e-12 + beta * (((v[:, None] - 1) ** 2 + (u - 1) ** 2) @ w))
        low = min(low, R.min()); cnt += len(v); neg += (R < -1e-6).sum()
    return cnt, neg, low
for X, lam in ((2, 8), (1, 20), (.5, 80), (.25, 300)):
    print('B R0 <= %.2f, Lambda = %d: points %d, negative %d, smallest scaled value %+.1e' % ((1 + X, lam) + minimum(X, lam, 6000)))
print('B control R0 <= 2, Lambda = 500 (one rare very long class): points %d, negative %d, smallest %+.1e' % minimum(1, 500, 1500, True))

# C
n = 2048; err = 0; low = np.inf; used = 0; allr = np.inf
for _ in range(3000):
    w, ig = mixture(); T = w @ (1 + ig)
    if (1 + ig).max() > 8 * T: continue
    L = np.exp(rng.uniform(-1, 5)); z = 2j * np.pi * np.fft.rfftfreq(n, 1 / n) / L; z[-1] = 0
    t = np.arange(n) / n; k = np.arange(1, 7); e = sum(rng.normal() / j * np.cos(2 * np.pi * (j * t + rng.random())) for j in k)
    J = np.exp(rng.uniform(.1, 2.5) * e); Jh = np.fft.rfft(J)
    y = np.fft.irfft(Jh / (1 + z), n); ug = np.stack([np.fft.irfft(Jh / (1 + z) / (1 + z * i), n) for i in ig], 1)
    Z = y + (ug * ig) @ w; sc = rng.uniform(.05, .98) / Z.max(); J, y, ug, Z = J * sc, y * sc, ug * sc, Z * sc
    if min(y.min(), ug.min()) <= 0: continue
    S = 1 - Z; rho = J.mean() / (J / S).mean(); ys = (1 - rho) / T; beta = ys / rho
    R, s, _ = rhs(w, ig, beta, ug / ys, y / ys); m = np.log(S / rho).mean()
    err = max(err, abs(m - R.mean()) / (1e-3 + np.abs(R).mean()))
    if rho >= 1 / 3: used += 1; low = min(low, m / np.var(S / rho)); assert R.min() > -1e-9
print('C periodic J: largest relative error of <ln s> = <rhs>: %.1e; rho >= 1/3 in %d cases, smallest <ln s>/Var(s) = %.3f' % (err, used, low))
