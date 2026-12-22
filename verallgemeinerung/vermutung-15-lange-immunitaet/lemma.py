"""Direct attack on the two hand-made parts of SATZ.md.  Floating point: a hint, not a proof.

1. Lemma of step 3: F(s, Z) < 0 for all admissible parameters and states with s != 1.
2. Step 2: for random rates with R0 above the limit, the bounds on p0, t and n + t that the lemma needs.
A is the number K = 1 + n of SATZ.md.
Usage: python3 lemma.py SEED SECONDS
"""
import sys
import time

import numpy as np

rng = np.random.default_rng(int(sys.argv[1]))


def lemma(n_par, delta=None):
    """number of parameter sets with F > 0 somewhere, and the largest F/min(psi, sqrt s) (lemma: negative)"""
    u = rng.random((6, n_par))
    de = np.where(u[0] < .5, 1 / 6, u[1] / 6) if delta is None else np.full(n_par, delta)
    with_p = u[2] < .6
    t = np.where(with_p, 1.5 * u[3], 7 * u[3])
    t = np.where(rng.random(n_par) < .3, t * 10**(-4 * rng.random(n_par)), t)
    n = (7 - t) * np.where(u[4] < .3, 0, rng.random(n_par)**4)
    p = np.where(with_p, np.minimum(np.minimum(1 / 3, 1 / (3 * t)), 4 / (9 * t * t)) * np.where(u[5] < .5, 1, rng.random(n_par)), 0)
    A = 1 + n
    eps = t * (1 + A) / (A * A + A * t - p * t * t)
    de, t, n, p, A, eps = [v[:, None] for v in (de, t, n, p, A, eps)]
    smax = 1 + (A + de) / t
    g = np.linspace(0, 1, 402)[1:-1]
    s = np.hstack([np.broadcast_to(g**2, (n_par, 400)), np.exp(np.log(smax) * g), 1 + np.minimum(4 * de / t, smax - 1) * g])
    top = de - t * (s - 1)
    Z = np.clip(t * (s - 1) * (1 / s - eps) / (2 * eps), -A, top)        # exact maximiser, F is concave in Z
    psi = 2 * np.sqrt(s) + 1 / s - 3
    F = Z * (s - 1) * (1 / s - eps) - n * (s - 1)**2 / s - psi + eps * (p * t * (s - 1)**2 - Z * Z / t)
    m = np.where(np.abs(s - 1) > 1e-4, F / np.minimum(psi, np.sqrt(s)), -np.inf).max(1)
    return (m >= 0).sum(), m.max()


def bounds(n_par):
    """number of rate sets that violate what step 2 claims (units: infectious period 1, infected at equilibrium 1)"""
    al, ka, ga = np.exp(rng.uniform(-7, 7, (3, n_par)))
    ka *= rng.random(n_par) < .8
    ga = np.where((rng.random(n_par) < .2) & (ka > 0), ka * np.exp(rng.uniform(0, .01, n_par)), ga)
    Gam = ga * (al + ka) / (al + ga)
    al, ka, ga = al / Gam, ka / Gam, ga / Gam
    de = np.where(rng.random(n_par) < .5, 1 / 6, np.exp(-rng.exponential(2, n_par)) / 6)
    nu = np.where(rng.random(n_par) < .3, 0, rng.random(n_par)**3)
    nu = np.where(rng.random(n_par) < .2, 1, nu)
    use = de + nu <= 4 * ga
    m = al + ga
    nt = 1 + de + (nu + de) * (1 + (ka - nu) / m)                         # worst case: R0 on the limit
    t = nt * de / (de + nu)
    p0 = np.maximum(1 - ka + (nu - ka) * (nu + de) / m, 0) * m / (m + ka + de)**2
    tol = 1 + 1e-9
    low = (t <= 1.5 * tol) & (p0 <= tol * 5 / 16) & (p0 * t <= tol / 3) & (p0 * t * t <= tol * 4 / 9) & (nt <= 3.5 * tol)
    high = (ka > 1 - 1e-9) & (nt <= 7)
    return (use & ~np.where(ka > ga, high, low)).sum(), use.sum()


if __name__ == '__main__':
    end = time.time() + float(sys.argv[2])
    bad = tot = badr = totr = 0
    worst = -np.inf
    while time.time() < end:
        b, w = lemma(2000)
        bad, tot, worst = bad + b, tot + 2000, max(worst, w)
        b, k = bounds(200000)
        badr, totr = badr + b, totr + k
    print(f'lemma: F >= 0 in {bad} of {tot} parameter sets, largest F/min(psi, sqrt s) = {worst:.4f}')
    print(f'step 2: bounds violated in {badr} of {totr} rate sets')
    for d in (.2, .25, .3, .5):
        b, w = lemma(20000, d)
        print(f'control, lemma with delta = {d}: F >= 0 in {b} of 20000, largest {w:.4f}')
