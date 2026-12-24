"""Floating-point checks (hints only).
1. The companion example begleit-drei-staedte.json: equilibrium, eigenvalues (two Jacobians), wave with two solvers.
2. Examples C and D: wave with two solvers from two different starts, thresholds in the immunity duration T."""
import json, os
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, fsolve
from modell import jac, rho, single, tilde, rhslog

def plain(t, s, W, M, g1, g2, d1, d2):
    n = len(g1); u, v, p, q = s.reshape(4, n); x = 1-u-v-p-q
    return np.r_[x*(W@u)-g1*u, x*(M@v)-g2*v, g1*u-d1*p, g2*v-d2*q]

def wave(name, P, u, v, T, short, f=(1.02, 1.)):
    W, M, g1, g2, d1, d2 = P; n = len(u); u, v = u*f[0], v*f[1]; p, q = g1*u/d1, g2*v/d2
    assert (1-u-v-p-q).min() > 0, 'start not admissible'
    te = np.linspace(0, T, 40001); m = te <= short
    a = solve_ivp(rhslog, (0, T), np.r_[np.log(u), np.log(v), p, q], args=P, method='LSODA', rtol=1e-11, atol=1e-13, t_eval=te)
    b = solve_ivp(plain, (0, short), np.r_[u, v, p, q], args=P, method='Radau', rtol=1e-10, atol=1e-20, t_eval=te[m])
    Y = np.exp(a.y[:2*n]); L = te > .8*T; h = np.log(Y[0][L]); h -= h.mean(); t = te[L]
    print(name, 'LSODA/Radau max difference', abs(b.y[:2*n]-Y[:, m]).max(), '\n  min', Y[:, L].min(1), '\n  max', Y[:, L].max(1),
          '\n  period', np.diff(t[1:][(h[1:] > 0) & (h[:-1] <= 0)])[-3:])

here = os.path.dirname(os.path.abspath(__file__))
J = json.load(open(os.path.join(here, 'begleit-drei-staedte.json')))
A = np.array(J['W']); g = np.array(J['g']); d = np.array(J['d']); y = np.array(J['gleichgewicht_y'])
P = (A[:, :, 0], A[:, :, 1], g[:, 0], g[:, 1], d[:, 0], d[:, 1]); F = lambda s: plain(0, s, *P)
s = fsolve(F, np.r_[y[:, 0], y[:, 1], (y*g/d)[:, 0], (y*g/d)[:, 1]], xtol=1e-14)
print('companion: residual', abs(F(s)).max(), 'difference to file', abs(s[:6]-np.r_[y[:, 0], y[:, 1]]).max())
K = np.array([(F(s+1e-6*e)-F(s-1e-6*e))/2e-6 for e in np.eye(12)]).T
print('  largest eigenvalue', max(np.linalg.eigvals(K), key=lambda z: z.real))
wave('companion', P, s[:3], s[3:6], 12000, 12000)

def example(W, M, T, US, VS):
    n = len(W); o = np.ones(n); U, V = np.array(US, float), np.array(VS, float)
    return (np.array(W, float), np.array(M, float), o, o, o/T, o/T), U/(1+T), V/(1+T), 1-U-V
def top(E, T):
    (W, M, o, _, d, _), u, v, x = example(E[0], E[1], T, E[2], E[3]); q = lambda a: a[None]
    return max(np.linalg.eigvals(jac(q(W), q(M), q(o), q(o), q(d), q(d), q(u), q(v), q(x)))[0], key=lambda z: z.real)
C = ([[2.994, .018], [.01, 1.47]], [[0, 5.4], [.002, 1.4964]], [1/6, 1/18], [1/2, 5/18])
D = ([[3, 1, 1], [0, 2, 4], [3, 0, 1]], [[2, 6, 0], [0, 5, 2], [1, 0, 0]], [4/12, 6/12, 6/12], [6/12, 4/12, 2/12])
for name, E in (('C', C), ('D', D)): print(name, 'R0', rho(np.array(E[0], float)), rho(np.array(E[1], float)))
print('unstable for T above: C', brentq(lambda T: top(C, T).real, 300, 1000), ' D', brentq(lambda T: top(D, T).real, 5, 100))
for f in ((1.02, 1.), (.3, 1.5)): PD = example(D[0], D[1], 100, D[2], D[3]); wave('D', *PD[:3], 20000, 4000, f)
for f in ((1.02, 1.), (.5, 1.5)): PC = example(C[0], C[1], 1000, C[2], C[3]); wave('C', *PC[:3], 150000, 30000, f)
