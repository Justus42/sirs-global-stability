"""Exact check of the one-city identity (6) in SATZ.md, for an arbitrary force of infection f = F f*:

    U' = J [F - ln F - (w - ln w)] - J h(si F / w) - D,     D as in (5).

U' is computed from the differential equations for (x, y, z), not from the formulas of the proof.
Logarithms are independent symbols, so everything is a rational function.
  identity.py            40 random rational points, exact fractions, with controls
  identity.py symbolic   the same identity as rational functions (sympy)
The last lines check formula (9), births (SATZ.md, section 6), and formula (8), cities with d = 0.
"""
import random
import sys
from fractions import Fraction


def defect(v, k0_factor=1, clip=None):
    """U' - right-hand side.  v: s, rho, q (= N*/N), t (scale of the equilibrium), F, rates, R (= rho_0(S)), logs."""
    s, rho, q, t, F, ga, de, mu, d, R, lnsi, lnw, lnF = v
    e, r = de + mu, ga + d + mu
    is_, rs = e * t, ga * t                          # equilibrium shares: e rho* = gamma i*
    ss = 1 - is_ - rs
    La = mu + d * is_                                # units: N* = 1
    J = r * is_
    f = F * J / ss
    N = 1 / q
    x, y, z = s * N, (1 - s - rho) * N, rho * N
    dx, dy, dz = La - mu * x + de * z - x * f, x * f - r * y, ga * y - e * z
    dN = dx + dy + dz
    i, nu, nus = y / N, La / N, La
    S, Ss = N + d / ga * z, 1 + d / ga * rs
    dS = dN + d / ga * dz
    si, w, ka = s / ss, i / is_, rho / rs
    g, gs = ga + d * rho, ga + d * rs
    k0 = (e + nus - de * is_) / e
    ds, di, drho = (dx - s * dN) / N, (dy - i * dN) / N, (dz - rho * dN) / N
    dU = ((1 - 1 / si) * ds + (1 - 1 / w) * di
          + (d * (rho - rs) + de * rs * (1 - rs / rho)) / g * drho
          + nus / d * (1 - 1 / N) * dN
          + nus * gs / (e * d) * (1 / Ss - 1 / S) * dS
          + k0_factor * k0 * (rs - R) * dS / S)
    h1, h2 = 1 / si - 1 + lnsi, si - 1 - lnsi        # h(1/si), h(si)
    D = (nus * (h1 + (1 - s) * (q - 1) * (1 / si - 1 / q)) + de * rs * (h1 + (1 - s) * (ka - 1) * (1 / si - 1 / ka))
         + mu * ss * h2 + mu * nus * (1 - ss) / (d * is_) * (q - 1) * (q - 1) / q
         + k0 * dS / S * (R - rho))
    return dU - (J * (F - lnF - w + lnw) - J * (si * F / w - 1 - (lnsi + lnF - lnw)) - D)


def defect_births(v, k=1):
    """The same for the shares with births b N (model B, SATZ.md section 6), formula (9).  k = 1; k != 1 is the control."""
    s, rho, _, t, F, ga, de, b, d, _, lnsi, lnw, lnF = v
    # equilibrium: gamma i* = e rho* with e = de + b - d i*; t is used for i* in (0, 1)
    is_ = t * (de + b) / (1 + d * t)                 # then e = (de + b)/(1 + d t) > 0
    e = de + b - d * is_
    rs = ga * is_ / e
    ss, m = 1 - is_ - rs, b - d * is_
    J = (ga + d + m) * is_
    f, i = F * J / ss, 1 - s - rho
    ds = b * (1 - s) + de * rho - s * f + d * s * i
    di = s * f - (ga + d + b) * i + d * i * i
    dr = ga * i - (de + b) * rho + d * i * rho
    si, w, ka, g = s / ss, i / is_, rho / rs, ga + d * rho
    dU = (1 - 1 / si) * ds + (1 - 1 / w) * di + (d * (rho - rs) + k * de * rs * (1 - rs / rho)) / g * dr
    h1, h2 = 1 / si - 1 + lnsi, si - 1 - lnsi
    D = (b * h1 + de * rs * (h1 + (1 - s) * (ka - 1) * (1 / si - 1 / ka)) + m * ss * h2
         + d / g * (e - de * is_) * (rho - rs) * (rho - rs))
    return dU - (J * (F - lnF - w + lnw) - J * (si * F / w - 1 - (lnsi + lnF - lnw)) - D)


def defect_d0(v, k=1):
    """Cities without disease deaths (d = 0, N not at equilibrium), formula (8).  k != 1 is the control."""
    s, rho, q, t, F, ga, de, mu, _, _, lnsi, lnw, lnF = v
    e, r, nus, nu = de + mu, ga + mu, mu, mu * q
    is_, rs = e * t, ga * t
    ss, i, J = 1 - is_ - rs, 1 - s - rho, r * is_
    f = F * J / ss
    ds, di, dr = nu * (1 - s) + de * rho - s * f, s * f - (ga + nu) * i, ga * i - (de + nu) * rho
    si, w, ka, M = s / ss, i / is_, rho / rs, nu - nus
    dU = (1 - 1 / si) * ds + (1 - 1 / w) * di + k * de * rs / ga * (1 - 1 / ka) * dr
    h1, h2 = 1 / si - 1 + lnsi, si - 1 - lnsi
    D = (mu * h1 + de * rs * (h1 + (1 - s) * (ka - 1) * (1 / si - 1 / ka)) + mu * ss * h2
         + M * (1 / si - 1 - (1 - de * rs / ga) * (rho - rs)))
    return dU - (J * (F - lnF - w + lnw) - J * (si * F / w - 1 - (lnsi + lnF - lnw)) - D)


def points(n, seed=1):
    rng = random.Random(seed)
    fr = lambda: Fraction(rng.randint(1, 60), rng.randint(1, 60))
    for _ in range(n):
        a, b, c = fr(), fr(), fr()
        ga, de, mu, d = fr(), fr(), fr(), fr()
        t = 1 / ((de + mu + ga) * (1 + fr()))        # s* > 0
        yield (a / (a + b + c), b / (a + b + c), fr(), t, fr(), ga, de, mu, d, fr(), fr(), fr(), fr())


if __name__ == "__main__":
    if sys.argv[1:] == ["symbolic"]:
        import sympy as sp
        v = sp.symbols("s rho q t F gamma delta mu d R lnsi lnw lnF")
        E = defect(v)
        print("identity (9), births:", all(sp.cancel(sp.together(c)) == 0 for c in sp.Poly(
            sp.numer(sp.together(defect_births(v))), *(v[k] for k in (4, 10, 11, 12))).coeffs()), flush=True)
        # E is a polynomial of degree one in F, R and the logarithms
        zero = {v[k]: 0 for k in (4, 9, 10, 11, 12)}
        for k in (4, 9, 10, 11, 12):
            print("coefficient of", v[k], "vanishes:", sp.cancel(sp.together(sp.diff(E, v[k]))) == 0, flush=True)
        num = sp.numer(sp.together(E.subs(zero)))
        print("rest vanishes:", sp.expand(num) == 0, flush=True)
    else:
        P = list(points(40))
        print("identity (6), 40 rational points, exact:", all(defect(p) == 0 for p in P))
        print("control, k0 doubled in U only, points with defect:", sum(defect(p, 2) != 0 for p in P), "of 40")
        print("identity (9), births, 40 rational points, exact:", all(defect_births(p) == 0 for p in P))
        print("control, wrong weight, points with defect:", sum(defect_births(p, 2) != 0 for p in P), "of 40")
        print("identity (8), d = 0, 40 rational points, exact:", all(defect_d0(p) == 0 for p in P))
        print("control, wrong weight, points with defect:", sum(defect_d0(p, 2) != 0 for p in P), "of 40")
