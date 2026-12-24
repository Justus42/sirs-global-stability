"""Lemma 1 (random, own code), table in 8a case 5 with 30 digits, and the end-point inequality T of case 5 by descent."""
import numpy as np, mpmath as mp
np.seterr(all="ignore")
mp.mp.dps = 30
q = [mp.e**-1] + [mp.mpf(t) for t in ("0.375", "0.39", "0.42", "0.5", "0.6", "0.7", "0.77")]
A4 = lambda q: (1 - q) * ((1 + q) / (3 * q * q) - 1)
hh = lambda q: q - 1 - mp.log(q)
print("table 8a:", all((4 * A4(a) + 2.25)**2 / 100 < 2 * hh(b) for a, b in zip(q, q[1:])), "A4(0.77) =", mp.nstr(A4(q[-1]), 4))
for a, b in zip(q, q[1:]):
    print("  ", mp.nstr(a, 4), mp.nstr(b, 4), mp.nstr((4 * A4(a) + 2.25)**2 / 100, 4), mp.nstr(2 * hh(b), 4))
rng = np.random.default_rng(5); M = 1500000
f1 = lambda X: X - np.log1p(X)
r = 1 + np.exp(rng.uniform(-9, 9, M)); k = np.where(rng.random(M) < .5, rng.random(M), 1 - np.exp(rng.uniform(-14, 0, M)))
ga = (r - k) / (r - 1); th = ga / r; l = np.exp(rng.uniform(-5, 7, M))
g = np.where(rng.random(M) < .5, rng.random(M), 1 - np.exp(rng.uniform(-9, 0, M))); N = (1 + l) * np.where(rng.random(M) < .5, 1, rng.random(M))
eps = 1 / (2 + (1 + l) * (1 + (1 - k) * ga / (ga - th)**2))
X = g * N
for sign in (1, -1):
    Th = np.where(rng.random(M) < .5, th * rng.random(M), np.minimum(np.sqrt(1 - k) * X / (1 + X) * np.exp(.5 * rng.normal(size=M)), th * (1 - 1e-12)))
    T = -Th / th if sign > 0 else np.exp(rng.uniform(-9, 9, M))
    t = th * T
    E = np.where(t >= -1 + eps, t - np.log1p(t), (1 - eps) - np.log(eps) - (1 - eps) / eps * (t + 1 - eps) - 2 * (1 - eps))
    # tangent at -1+eps: value (-1+eps) - ln eps, slope -(1-eps)/eps
    E = np.where(t >= -1 + eps, t - np.log1p(t), (-1 + eps) - np.log(eps) - (1 - eps) / eps * (t + 1 - eps))
    loss = (1 - k) / r * N / (1 + T / r) * T                 # (1-ka) a* v T
    if sign > 0: d = g * loss + E + f1(np.sqrt(1 - k) * X)
    else: d = -g * loss + E + (1 - k) * f1(X)
    tol = 1e-12 * (1 + X + abs(E))
    print("Lemma 1, G>0" if sign > 0 else "Lemma 1, G<0", "violated:", int((d < -tol).sum()), "of", M, " smallest", f"{d.min():.1e}", " cases with Theta>1:", int((-t > 1).sum()))
    if sign > 0:
        E2 = t - np.log1p(t); d2 = g * loss + np.where(t > -1, E2, 0) * 0 + E * 0.5 + f1(np.sqrt(1 - k) * X)
        print("   control, half reserve: violated", int((d2 < -tol).sum()))
# T >= 0 for case 5, all of it, before (20)
u01 = rng.random
de = 2 * np.where(u01(M) < .5, u01(M), 1 - np.exp(rng.uniform(-9, 0, M))); a = de - de**2 / 4
lam = (1 - a) / a * np.where(u01(M) < .4, 1, u01(M)); n = np.exp(rng.uniform(-12, 6, M)); l = n + lam
mu = np.where(u01(M) < .5, u01(M), np.exp(rng.uniform(-12, 0, M))); q = np.where(u01(M) < .6, u01(M), np.exp(-np.exp(rng.uniform(-6, 2, M))))
u = 1 / q**2 - 1
N = np.maximum(0, 1 - l * u + (1 - mu) * a * lam / mu)
be = 1 / (1 - a) - 1
h = lambda q: q - 1 - np.log(q)
Tt = 2 * h(q) + 2 * mu * l * (1 - q)**2 / q + (1 - mu) * (np.log1p(be * N) - q * de) + n * (be / q**2 - q * de + 1 / q**2 - 3 + 2 * q)
print("8a case 5, T:", "violated", int((Tt < -1e-11 * (1 + n * be / q**2)).sum()), "of", M, " smallest T/(1-q)^2", f"{(Tt / (1 - q)**2)[(1 - q) > 1e-5].min():.2e}")
Tc = Tt - 2 * h(q)
print("   control without 2h(q): violated", int((Tc < -1e-9 * (1 + n * be / q**2)).sum()))
