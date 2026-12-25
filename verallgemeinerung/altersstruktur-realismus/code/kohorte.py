"""Equilibrium cohort of an age-structured SIRS model with separable contacts.

    s' = -J b s + w r,  i' = J b s - g i,  r' = g i - w r,  (s,i,r)(0) = (1,0,0)
    Phi(J) = (1/J) * int h(a) i(a;J) l(a) da          (l = survival)

Direct transmission: endemic equilibria are the J > 0 with K*Phi(J) = 1, R0 = K*Phi(0).
Vector transmission: K*Phi(J) = 1/(1 - J/V).  Both need Phi to increase somewhere
for more than one equilibrium when R0 > 1.

With Q = J di/dJ - i and P = J ds/dJ one has J^2 Phi'(J) = int h l Q and
    P' = -(J b + w) P - w (Q + i) - J b s,   Q' = J b P - g Q,   P(0) = Q(0) = 0.
Rates are piecewise constant on a grid; each cell is solved by a matrix exponential.
"""
import numpy as np
from scipy.linalg import expm


def cohort(J, da, b, g, w):
    """Cell-edge values (n+1,4) of s,i,P,Q and exact cell integrals (n,4)."""
    n = len(da)
    M = np.zeros((n, 9, 9))
    Jb = J * np.asarray(b, float)
    g = np.asarray(g, float); w = np.asarray(w, float)
    M[:, 0, 0] = -(Jb + w); M[:, 0, 1] = -w; M[:, 0, 8] = w
    M[:, 1, 0] = Jb; M[:, 1, 1] = -g
    M[:, 2, 0] = -Jb; M[:, 2, 1] = -w; M[:, 2, 2] = -(Jb + w); M[:, 2, 3] = -w
    M[:, 3, 2] = Jb; M[:, 3, 3] = -g
    for k in range(4):
        M[:, 4 + k, k] = 1.0
    X = expm(M * np.asarray(da, float)[:, None, None])
    x = np.array([1.0, 0, 0, 0]); xs = [x]; ints = []
    for k in range(n):
        v = X[k][:8, :4] @ x + X[k][:8, 8]
        x = v[:4]; xs.append(x); ints.append(v[4:])
    return np.array(xs), np.array(ints)


def phi(J, da, b, g, w, h, l):
    """Phi(J) and J*Phi'(J) (h, l constant on cells)."""
    _, I = cohort(J, da, b, g, w)
    hl = np.asarray(h) * np.asarray(l)
    return hl @ I[:, 1] / J, hl @ I[:, 3] / J


def curve(Js, *a):
    return np.array([phi(J, *a) for J in Js])


def refine(lengths, rates, n):
    """Split stages into about n equal cells; returns da and the refined rate arrays."""
    L = sum(lengths); da = []; out = [[] for _ in rates]
    for k, x in enumerate(lengths):
        m = max(1, int(round(n * x / L)))
        da += [x / m] * m
        for o, r in zip(out, rates):
            o += [r[k]] * m
    return np.array(da), [np.array(o) for o in out]
