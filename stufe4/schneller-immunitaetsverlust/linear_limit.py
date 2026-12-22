"""How far down could d/g go if every city is treated separately against the worst input? Needs numpy.

Near the equilibrium, with g = 1: p' = s - p - k (p + q/d), q' = d (p - q). Here s is a weighted mean of
the p_j of the other cities and k = y*/x* > 0. If |s| <= 1 forces |p| < 1, the largest deviation shrinks.
The best possible bound on |p| is the integral of |h|, h being the response of p to a short pulse of s.
Printed: the largest such integral over k. Below 1 the method can work, above 1 it cannot.
This is a numerical hint about the linearised system only.
"""
import numpy as np


def gain(k, d):
    A = np.array([[-(1 + k), -k / d], [d, -d]], dtype=complex)
    lam, V = np.linalg.eig(A)
    end = 60 / min(abs(lam.real))
    t = np.concatenate([[0], np.geomspace(1e-5, end, 40000)])
    c = np.linalg.solve(V, np.array([1, 0], dtype=complex))
    H = (np.exp(np.outer(t, lam)) @ (V[0] * c / lam)).real  # antiderivative of h
    return np.abs(np.diff(H)).sum()


ks = np.geomspace(1e-3, 1e2, 81) * 1.00013
for d in (1, 0.75, 0.5, 0.3, 0.2, 0.18, 0.17, 0.16, 0.15, 0.14, 0.1, 0.05):
    g = [gain(k, d) for k in ks]
    print(f"d/g = {d:<5} largest integral {max(g):.4f} at k = {ks[int(np.argmax(g))]:.3g}")
