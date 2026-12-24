"""Follow-up in 60 digits / corrected checks: descent candidates, J' sign pattern, interval structure of (9) for beta >= 1."""
import numpy as np
from mpmath import mp, mpf, exp, log, sqrt
mp.dps = 60
def kermin(lb, lz, ls):
    b, z, s = exp(mpf(lb)), exp(mpf(lz)), exp(mpf(ls)); lz = mpf(lz)
    chi = exp(-lz / 2) if z >= 1 else 1 - lz / 2
    q = max(mpf(1), b); d = 1 + b; e = s + 1 - (1 - b) * z if b <= 1 else s + b
    M = s
    if e > 0 and sqrt(d * e) / chi > s: M = sqrt(d * e) / chi
    B = s - M + b * z
    return z / s - z + log(s) + (1 - chi**2) / q * B + (d / M - 1) * (B / q - z + 1)
for v in [(-29.369, -1.2198e-08, 6.4102e-11), (-22.04, 29.73, -4.5884e-06), (-23.575, 27.746, -0.00010777), (-24.166, 28.002, .00017475), (-29.998, 27.177, -1.058e-07)]:
    print("descent candidate in 80 digits:", v, mp.nstr(kermin(*v), 6))
# extreme corners in 80 digits
mp.dps = 700
rng = np.random.default_rng(5); bad = 0; m = mpf(9)
for i in range(24000):
    L = [1e-6, 1e-2, 1, 10, 60, 300][i % 6]; Lb = [1, 60, 300][i % 3]
    k = kermin(rng.uniform(-Lb, Lb), rng.uniform(-L, L), rng.uniform(-L, L)); bad += k <= 0; m = min(m, k)
print("24000 states, logs up to 300 and down to 1e-6, 700 digits: nonpositive:", bad, " smallest value", mp.nstr(m, 4))
w = np.exp(np.linspace(-6, 5, 3000))[:, None]; c = 1 + w; z = np.exp(-2 * w); s1 = (1 + np.sqrt(1 + 2 * c * c)) / c**2
r = np.exp(-w) + np.linspace(0, 1, 2001)[None] * (np.minimum(1, np.sqrt(s1)) - np.exp(-w))
dJ = 2 / r - 2 * z / r**3 - 2 * c * c * r + 2 * c; dJ[:, 0] = (2 * c * (1 - c * np.exp(-w)))[:, 0]; tol = 1e-11 * (1 / r + c * c * r).max(axis=1, keepdims=True); sg = np.where(dJ > tol, 1, np.where(dJ < -tol, -1, 0)); sg[:, 0] = 1
sg = np.array([np.where(q == 0, 0, q) for q in sg]); sg = np.maximum.accumulate((sg < 0), axis=1) * (sg > 0)
print('step 7(ii): positive J-prime after a negative one (must be 0):', int(sg.sum()), 'left end positive:', bool((dJ[:, 0] > 0).all()))
z = np.exp(-rng.exponential(3, 400000)); s = np.exp(rng.normal(0, 3, 400000)); C = 1 - np.log(z) / 2
b = np.sort(np.exp(rng.exponential(4, (2, 400000))), axis=0); ok = lambda b: (1 + b) * (s + b) >= (C * s) ** 2
print("step 5, beta>=1: (9) at beta but not at larger beta:", (ok(b[0]) & ~ok(b[1])).sum())
