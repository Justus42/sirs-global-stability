"""Shared by the exact programs of this review: the claims of vermutung-15-passivitaet/SATZ.md restated in rational arithmetic.

Written from the text of SATZ.md, not from its programs.  Everything is computed from the four equations of
arXiv 2109.05122, system (1), with births; the reduced quantities of SATZ.md, section 3, are derived from that state.
Letters: al, ka, ga, de, nu, mu are the paper's alpha, delta_A, delta_I, gamma, nu, mu.
"""
from fractions import Fraction as F


def original_field(par, bA, bI, S, A, I, R):
    al, ka, ga, de, nu, mu = par
    J = (bA * A + bI * I) * S
    return (mu - J - (mu + nu) * S + de * R, J - (al + ka + mu) * A, al * A - (ga + mu) * I,
            ka * A + ga * I + nu * S - (de + mu) * R)


def paper_R0(par, bA, bI):
    al, ka, ga, de, nu, mu = par
    return (bA + al * bI / (ga + mu)) * (de + mu) / ((al + ka + mu) * (nu + de + mu))


class Reduced:
    """Births absorbed, Gamma = 1, a* + y* = 1."""

    def __init__(self, par, R0, q):
        al, ka, ga, de, nu, mu = par
        r, g = al + ka + mu, ga + mu
        self.par, self.q, self.R0 = par, q, R0
        self.Gamma = G = g * r / (al + g)
        self.al, self.ka, self.ga, self.de, self.nu = al / G, (ka + mu) / G, g / G, de / G, (nu + mu) / G
        # equilibrium of the original model, from x* = X0/R0 and the balance of the first equation
        X0 = (mu + de) / (mu + nu + de)
        xs = X0 / R0
        a = ((mu + de) - (mu + nu + de) * xs) / (r + de + de * al / g)
        self.eq = xs, a, al * a / g
        self.bA, self.bI = (1 - q) * r / xs, q * r * g / (al * xs)
        lam = de / (de + mu)
        self.unit = lam / (lam * (a + al * a / g))       # original -> reduced units (lam cancels)
        self.total = 1 / (lam * (a + al * a / g))        # size of the population in reduced units
        self.m, self.l = self.al + self.ga, xs * self.unit
        m, k, d, n = self.m, self.ka, self.de, self.nu
        self.A, self.e0, self.D0 = n + d, m + k + d, m * (1 + d)
        self.h, self.Z0 = self.A / (1 + d), (n - 1) / (1 + d)
        self.th, self.P = n / self.A, R0 - 1
        self.b1 = n - k - self.Z0 * self.e0
        self.b2 = (m * (1 - n) - (k - n) * self.A) / (1 + d)
        self.c1 = self.b1 * self.e0 + self.Z0 * self.D0
        self.zs = self.total - self.l - 1

    def deviations(self, S, A, I):
        x, a, y = S * self.unit, A * self.unit, I * self.unit
        z = self.total - x - a - y
        xh, zh, yh = x - self.l, z - self.zs, y - self.al / self.m
        return xh, zh, yh
