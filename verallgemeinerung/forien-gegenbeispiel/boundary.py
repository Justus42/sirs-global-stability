"""Where does the instability begin? Floating point only (a hint, no proof).
Mean infectivity ~ exp(-t) (mean infectious time 1), recovery after an exponential time of mean 1, then protection with mean
duration T. Two ways to spread the loss of protection, both with the same mean T:
  individual: every person loses protection gradually, polynomial step 10x^3-15x^4+6x^5 centred at T, total width W <= 2T
  population: every person loses protection at once, after a Gamma distributed time with coefficient of variation cv
The table gives the largest W/T and the largest cv for which the endemic equilibrium is still unstable."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import brentq
gx, gw = leggauss(50); X = (gx + 1) / 2; Wt = gw / 2
Gam = lambda x: x**3 * (10 - 15 * x + 6 * x * x); IG = lambda x: x**4 * (2.5 - 3 * x + x * x)


def chi_individual(R0, T, W):
    a = T - W / 2                                       # infected Exp(1), then fully protected for a, then the step
    def G0(z, F): return (Wt * W * np.exp(-F * W * IG(X) - z * W * X)).sum() + np.exp(-F * W / 2 - z * W) / (z + F)
    F = brentq(lambda F: F * (1 + a + G0(0, F)) - R0, 1e-9, 1e3)
    g = np.exp(-F * W * IG(X)); gb = np.exp(-F * W / 2)
    def chi(z):
        f = np.exp(-a * z) / (1 + z)
        inn = np.array([(Wt * W * x * Gam(x * X) * np.exp(-z * W * x * (1 - X))).sum() for x in X])
        J = (Wt * W * Gam(X) * np.exp(-z * W * (1 - X))).sum()
        M = (Wt * W * g * inn).sum() + gb * (J / (z + F) + 1 / (F * (z + F)))
        return (1 - f) / z + f * G0(z, F) - F * M / (1 + z)
    return chi


def chi_population(R0, T, cv):
    F = (R0 - 1) / (1 + T); n = 1 / cv**2
    return lambda z: 1 + F * (1 - (1 + z * T / n) ** (-n) / (1 + z)) / z - 1 / (1 + z)


def growth(chi):
    """largest real part among oscillating roots with 0.02 < Im < 6, by winding numbers along vertical lines"""
    best = -9
    for y in np.geomspace(.03, 4, 28):
        z = complex(0, y)
        for _ in range(40):
            h = 1e-5; c = chi(z); d = (chi(z + h) - chi(z - h)) / (2 * h); s = c / d
            if abs(s) > .2: s *= .2 / abs(s)
            z -= s
            if z.real < -.5 or abs(z) > 9: break
            if abs(s) < 1e-10:
                if z.imag > .02 and abs(chi(z)) < 1e-7: best = max(best, z.real)
                break
    return best


def largest(make, lo, hi):
    if growth(make(lo)) <= 0: return "stable"
    if growth(make(hi)) > 0: return ">%.2f" % hi
    for _ in range(9):
        m = (lo + hi) / 2
        if growth(make(m)) > 0: lo = m
        else: hi = m
    return "%.2f" % lo


if __name__ == "__main__":
    print(" T    R0  | largest unstable W/T (individual) | largest unstable cv (population)")
    for T in (5, 10, 20, 50):
        for R0 in (1.5, 2, 3, 5):
            print("%3d  %.1f  | %8s | %8s" % (T, R0, largest(lambda w: chi_individual(R0, T, w * T), .01, 2.), largest(lambda c: chi_population(R0, T, c), .01, 1.)), flush=True)
