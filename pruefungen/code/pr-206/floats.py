"""Floating point only: eigenvalues, their dependence on T, simulations from several starts."""
import sys, numpy as np
from scipy.integrate import solve_ivp
from exact import EX, fr, jac_full
def ev(name, T=None):
    e = EX[name]; W, M = np.array(fr(e['W']), float), np.array(fr(e['M']), float); T = T or float(e['T'])
    x = np.array([float(eval(a)) for a in e['x']]); s = 1+float(e['T'])
    u, v = (np.array([float(eval(a)) for a in e[k]])*s/(1+T) for k in 'uv')
    J = np.array(jac_full(W.tolist(), M.tolist(), 1/T, x.tolist(), u.tolist(), v.tolist()), float)
    w = np.linalg.eigvals(J); return w[np.argsort(-w.real)], W, M, x, u, v, T
if __name__ == '__main__':
    for n in 'DC':
        w, *_ = ev(n); print(n, 'leading eigenvalues', w[:4], 'period', 2*np.pi/abs(w[0].imag))
        g = np.geomspace(1e-3, 1e6, 400); r = [ev(n, t)[0][0].real for t in g]
        cr = []
        for i in range(len(g)-1):
            if r[i]*r[i+1] < 0:
                a, b = g[i], g[i+1]
                for _ in range(50):
                    m = (a*b)**.5
                    if (ev(n, m)[0][0].real > 0) == (r[i+1] > 0): b = m
                    else: a = m
                cr.append((round(a, 6), 'unstable above' if r[i+1] > 0 else 'stable above'))
        print(n, 'sign changes in T from 1e-3 to 1e6:', cr)
