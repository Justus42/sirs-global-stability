"""Limit ring of n pairs (M, C) in logarithms: x = ln v, y = ln P,
     x_j' = m (exp(-x_j) - exp(-x_{j-1} - y_{j-1})),     y_j' = c (exp(-y_j) - exp(x_j)).
Floquet multipliers of a rotating wave (pair j = pair 0 delayed by j/n periods, period 1). Floating point only."""
import os
import sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'gegenbeispiel'))
import wave as wv  # noqa: E402


def rhs(x, y, m, c):
    return m*(np.exp(-x)-np.exp(-np.roll(x+y, 1, 0))), c*(np.exp(-y)-np.exp(x))


def shift_flow(x, y, m, c, tau, steps=40):
    """flow over tau, then rotate back by one pair; returns state and derivative"""
    n = len(x)
    dx, dy = np.zeros((n, 2*n)), np.zeros((n, 2*n))
    dx[:, :n] = np.eye(n)
    dy[:, n:] = np.eye(n)
    h = tau/steps

    def f(x, y, dx, dy):
        ex, ep, ey, ev = np.exp(-x), np.exp(-np.roll(x+y, 1, 0)), np.exp(-y), np.exp(x)
        return (m*(ex-ep), c*(ey-ev), m*(-ex[:, None]*dx+ep[:, None]*np.roll(dx+dy, 1, 0)), -c*(ey[:, None]*dy+ev[:, None]*dx))
    s = (x, y, dx, dy)
    for _ in range(steps):
        k1 = f(*s)
        k2 = f(*(a+h/2*b for a, b in zip(s, k1)))
        k3 = f(*(a+h/2*b for a, b in zip(s, k2)))
        k4 = f(*(a+h*b for a, b in zip(s, k3)))
        s = tuple(a+h/6*(b1+2*b2+2*b3+b4) for a, b1, b2, b3, b4 in zip(s, k1, k2, k3, k4))
    x, y, dx, dy = s
    return np.roll(x, -1), np.roll(y, -1), np.r_[np.roll(dx, -1, 0), np.roll(dy, -1, 0)]


def multipliers(G, l, m, c, n, steps=40):
    """l = ln(input of M) on the grid G. Returns multipliers over one period (sorted), closing error"""
    lv, lo, *_ = wv.limit_pair(G, l, m, c)
    E = G.ev((-np.arange(n)/n+.5) % 1-.5)
    x, y = E@lv, E@(lo-lv)
    x1, y1, A = shift_flow(x, y, m, c, 1/n, steps)
    ev = np.linalg.eigvals(A)
    ev = ev[np.argsort(-abs(ev))]
    return ev**n, max(abs(x1-x).max(), abs(y1-y).max()), (x, y)
