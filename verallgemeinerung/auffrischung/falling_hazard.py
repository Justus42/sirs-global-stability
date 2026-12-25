"""Theorem 2 needs a non-decreasing loss rate. Counterexample to the statement without it (all-or-nothing protection,
found by the reviewer of pull request 245): P = 0.7 exp(-a/2) + 0.3 exp(-a/260), R0 = 2, 1/79.4 doses per infectious period.
Closed forms, time unit: infectious period. Prints infected share for fixed and for purely random intervals."""
import numpy as np
from scipy.optimize import brentq

PARTS, R0, D = ((.7, 1 / 2), (.3, 1 / 260)), 2.0, 1 / 79.4


def fixed(M, F):
    """integrals of Q and E over one interval, and E at its end"""
    iQ = iE = end = 0
    for w, m in PARTS:
        k = w * m / (m - F); q = k * ((1 - np.exp(-F * M)) / F - (1 - np.exp(-m * M)) / m)
        iQ += q; iE += w * (1 - np.exp(-m * M)) / m + q
        end += w * np.exp(-m * M) + k * (np.exp(-F * M) - np.exp(-m * M))
    return iQ, iE, end


def random(nu, F):
    P = sum(w / (m + nu) for w, m in PARTS); Q = (1 - nu * P) / (nu + F)
    return Q, P + Q, nu * (P + Q)


def solve(policy, lo, hi):
    def gap(F):
        def dose_gap(x):
            q, l, e = policy(x, F); return e * (1 + D) - D - D * l
        x = brentq(dose_gap, lo, hi); e = policy(x, F)[2]
        return D * (1 - e) / (e * F) - 1 / R0, x
    Fs = np.geomspace(1e-5, 1.5, 400); v = [gap(F)[0] for F in Fs]
    roots = [brentq(lambda F: gap(F)[0], Fs[i], Fs[i + 1]) for i in range(399) if v[i] * v[i + 1] < 0]
    return [(F / R0, gap(F)[1]) for F in roots]


if __name__ == "__main__":
    for y, M in solve(fixed, 1e-3, 3000): print(f"fixed intervals:  infected {100*y:.4f} %, interval {M:.3f}")
    for y, nu in solve(random, 1e-5, 1e3): print(f"random intervals: infected {100*y:.4f} %, mean interval {1/nu:.3f}")
