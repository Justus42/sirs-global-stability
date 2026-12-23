"""Exact check in rational numbers: V' computed from the ORIGINAL system (1) with births, for the functions V of
SATZ.md sections 4, 5, 6 as typed in from the text.  No floating point, no code of the author.

For random rational rates and random rational states the program checks
  (i)  V' = (1-q) E0 + q E1 with E0, E1 as in the text's formula (2) (including the quadratic forms), and V' <= 0,
  (ii) the formulas (3) and (4) for the corner and the last formula of section 5.2.
Usage: python3 exact_model.py SEED SECONDS
"""
import random, sys, time
from collections import Counter
from fractions import Fraction as F
from math import isqrt

rnd = random.Random(int(sys.argv[1]))
from functions import case
end = time.time() + float(sys.argv[2])


def rat(lo, hi):                      # log-uniform rational, short numerator and denominator
    import math
    x = math.exp(rnd.uniform(math.log(lo), math.log(hi)))
    return F(x).limit_denominator(60) if x > .05 else F(1, max(1, round(1 / x)))


def draw_rates(kind):
    while True:
        ka = F(0) if rnd.random() < .25 else F(rnd.randint(0, 99), 100)     # kappa < 1 <=> kappa < gamma
        r = 1 + rat(1e-2, 50)
        ga = (r - ka) / (r - 1)
        al = r - ka
        m, Si, B = al + ga, al + ga + ka, 1 - ka
        f = Si - 1
        if kind == 'I':
            nu = ka + B * F(rnd.randint(1, 99), 100); de = rat(1e-3, 300)
        elif kind == 'II' and rnd.random() < .4:      # nu slightly above 1, delta below Sigma: here C > 1.85 occurs
            ka = F(rnd.randint(0, 30), 100); r = 1 + F(rnd.randint(40, 300), 100); ga = (r - ka) / (r - 1); al = r - ka
            m = al + ga; de = m * F(rnd.randint(5, 110), 100); w = 1 + F(rnd.randint(0, 100), 1000); nu = w * w
        elif kind == 'II':
            w = 1 + (F(isqrt(int(4 * Si * 10000)), 100) - 1) * F(rnd.randint(0, 100), 100)
            nu = w * w; de = rat(1e-3, 300)
            if nu > 4 * Si: continue
        elif kind == 'III':
            w = F(isqrt(int(4 * Si * 10000)) + 1, 100) * (1 + rat(1e-2, 5)); nu = w * w; de = rat(1e-3, 3000)
        else:                         # corner
            if ka > F(9, 10): continue
            de = f * f / B * (1 + rat(.05, 100)); w = (2 * m / B) * (1 + rat(.05, 5)); nu = w * w
        if r > 0 and al > 0:
            return al, ka, ga, de, nu


cnt = Counter()
while time.time() < end:
    kind = rnd.choice(['I', 'I', 'I', 'II', 'II', 'III', 'corner', 'corner'])
    al, ka, ga, de, nu = draw_rates(kind)
    if kind == 'I': P = rat(1e-3, 1.4) if rnd.random() < .7 else rat(1e-3, 1e4)
    elif kind == 'II': P = 4 * (al + ka + ga) / de * (1 + (al + ka + ga) / de) * (1 + rat(1e-3, 100))
    elif kind == 'III': P = 4 * nu / de * (1 + nu / de) * (1 + rat(1e-3, 100)) if rnd.random() < .7 else rat(1e-2, 1e4)
    else: P = rat(1e-3, .4) if rnd.random() < .7 else rat(.4, 1e4)
    w = F(isqrt(nu.numerator), isqrt(nu.denominator))
    res = case(al, ka, ga, de, nu, P, w if w * w == nu else None)
    if res is None: continue
    name, psi, S0, S1, ell = res
    r, m = al + ka, al + ga
    q = rnd.choice([F(0), F(1), F(rnd.randint(1, 99), 100)])
    # back to the original system with births mu and total population 1
    mu = min(ka, ga, nu) * rnd.choice([F(0), F(1, 2), F(1)])
    lam = de / (de + mu)
    total = (1 + nu * ell) / de + 1 + ell               # population in units a*+y* = 1:  x*+a*+y*+z*
    # total for the reduced system; original fraction w = W/(total*lam)
    k0, g0, n0 = ka - mu, ga - mu, nu - mu
    xs, as_, ys = ell, ga / m, al / m
    sc = total * lam
    # reduced: J = x(bA a + bI y) with J* = 1
    bA, bI = (1 - q) / (xs * as_), q / (xs * ys)
    bA0, bI0 = bA * sc, bI * sc
    X0 = xs / sc; R0 = (bA0 + al * bI0 / (g0 + mu)) * (de + mu) / ((al + k0 + mu) * (mu + n0 + de))
    assert R0 == 1 + P, (R0, 1 + P)
    for _ in range(6):
        # state: g = sqrt s <= sqrt R0, rho, share of immune
        top = isqrt(int((1 + P) * 10**6)) / F(1000)
        g = rnd.choice([top * F(rnd.randint(1, 1000), 1000), 1 + F(rnd.randint(-99, 99), rnd.choice([100, 1000, 10000])), F(1, rnd.randint(1, 1000))])
        if g <= 0 or g * g > 1 + P or g == 1: continue
        s = g * g
        rho = rnd.choice([rat(1e-3, 1e3), 1 / g * (1 + F(rnd.randint(-9, 9), 100)), 1 + F(rnd.randint(-99, 99), 1000)])
        Tm = total - ell * s
        if Tm <= 0: continue
        M = Tm * rnd.choice([F(rnd.randint(1, 999), 1000), F(1, rnd.randint(2, 10**6)), 1 - F(1, rnd.randint(2, 10**6)), F(1)])
        if rnd.random() < .4: M = min(Tm, 1 + F(rnd.randint(-99, 99), 1000))
        e = M / (as_ + ys * rho); v = rho * e
        x, a, y = ell * s / sc, as_ * e / sc, ys * v / sc
        z = 1 - x - a - y
        # z may be negative here for mu > 0: the text proves the inequality on the larger range (reduced z >= 0)
        J = x * (bA0 * a + bI0 * y)
        dx = mu - J - (mu + n0) * x + de * z
        da = J - (al + k0 + mu) * a
        dy = al * a - (g0 + mu) * y
        dX, dA, dYY = dx * sc, da * sc, dy * sc
        X, AA, YY = x * sc, a * sc, y * sc
        zh, yh = -(X - xs) - (AA - as_) - (YY - ys), YY - ys
        dz = -dX - dA - dYY
        V = (1 - as_ / AA) * dA + (1 - ys / YY) * dYY * q / (al * as_) + psi(g) * dX
        V += (1 - q) * S0(zh, yh, dz, dYY) + q * S1(zh, yh, dz, dYY)
        u = s - 1
        Y = 1 + de * zh - nu * (X - xs)
        E0 = e * (u - s * psi(g)) - u + psi(g) * Y + S0(zh, yh, dz, dYY)
        E1 = v * (u - s * psi(g)) + 2 - s * rho - 1 / rho + psi(g) * Y + S1(zh, yh, dz, dYY)
        assert V == (1 - q) * E0 + q * E1
        if name == 'corner small':
            eta, D, om = (nu + de) / (1 + de) / nu, Y - 1, rho - 1
            Fh = ka / r * e + (1 - ka / r) * v - 1; Mh = M - 1
            assert -E1 == u * om + om**2 / rho - u * Fh + v * u * u + eta * P * D * (D - Fh)
            assert -E1 == u * om + om**2 / rho + v * u * u + de / nu * u * Fh + eta * P * (D * D + de * Mh * Fh)
        cnt[name, 'states'] += 1
        if E0 >= 0: cnt[name, 'E0>=0'] += 1; print('VIOLATION E0', name, al, ka, ga, de, nu, P, g, rho, M)
        if E1 >= 0: cnt[name, 'E1>=0'] += 1; print('VIOLATION E1', name, al, ka, ga, de, nu, P, g, rho, M)
        # control: V without its quadratic forms must fail
        wrong = V - (1 - q) * S0(zh, yh, dz, dYY) - q * S1(zh, yh, dz, dYY)
        cnt[name, 'control (no quadratic form) > 0'] += wrong > 0
for k in sorted(cnt): print(*k, cnt[k])
