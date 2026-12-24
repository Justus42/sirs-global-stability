"""Own simulation of E1b, E2, E4 (numerical hint, no proof). ln y is integrated, so very small values stay resolved."""
import numpy as np
from scipy.integrate import solve_ivp
ring = lambda m: np.array([[-m[i] if i == j else m[i] if j == (i - 1) % len(m) else 0. for j in range(len(m))] for i in range(len(m))])
two = np.array([[-1, 1], [1, -1]])/400
E = {'E1b': (two, .002, [46e-6, 790e-6], np.array([[.99, .01]]*2)), 'E2': (ring([1/48, 1, 1/156]), .002, [47e-7, 820e-6, 220e-6], np.eye(3)),
     'E4': (ring([1/31, 5, 1/112]), .002, [86e-6, 3700e-6, 810e-6], np.eye(3))}
def run(P, W, d, y0, z0, T):
    n = len(y0); off = P*(1 - np.eye(n)); m = -np.diag(P)
    def f(t, u):
        y = np.exp(u[:n]); z = u[n:]; x = 1 - y - z; F = W@y
        return np.r_[(x*F + off@y)/y - 1 - m, y - d*z + P@z]
    return solve_ivp(f, (0, T), np.r_[np.log(y0), z0], method='LSODA', rtol=1e-10, atol=1e-12, dense_output=True).sol
for name, (P, d, y, S) in E.items():
    y = np.array(y); n = len(y); z = np.linalg.solve(d*np.eye(n) - P, y); x = 1 - y - z
    W = ((y - P@y)/x)[:, None]*S/y[None, :]
    for lab, Pm, y0, z0 in (('1% off', P, 1.01*y, z), ('outbreak', P, np.full(n, 1e-4), np.zeros(n)),
                            ('movement 20x', 20*P, np.full(n, 1e-4), np.zeros(n)), ('no movement', 1e-12*P, np.full(n, 1e-4), np.zeros(n))):
        s = run(Pm, W, d, y0, z0, 40000); t = np.linspace(30000, 40000, 200001); Y = np.exp(s(t)[:n]); i = n - 1
        pk = t[1:-1][(Y[i, 1:-1] > Y[i, :-2]) & (Y[i, 1:-1] > Y[i, 2:]) & (Y[i, 1:-1] > .5*Y[i].max())]
        wave = Y.max(1)/Y.min(1) > 1.01
        R0 = max(abs(np.linalg.eigvals(np.linalg.solve(np.eye(n) - Pm, W))))
        print(f'{name:4}{lab:13} R0 {R0:.3f} | t in [30000, 40000]: max y/y*', (Y.max(1)/y).round(4), 'min y/y*', [f'{v:.2e}' for v in Y.min(1)/y],
              '| wave, period %.1f' % np.diff(pk).mean() if wave.all() and len(pk) > 2 else '| at rest or extinct')
