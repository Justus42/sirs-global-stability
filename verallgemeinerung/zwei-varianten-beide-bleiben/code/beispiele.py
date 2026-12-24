"""Examples D and C: how rare does a variant get? Floating point, hints only."""
import numpy as np
from scipy.integrate import solve_ivp
from angriff import facts, rhs

EX = {'D': ([[3, 1, 1], [0, 2, 4], [3, 0, 1]], [[2, 6, 0], [0, 5, 2], [1, 0, 0]], 100, 20000),
      'C': ([[2.994, .018], [.01, 1.47]], [[0, 5.4], [.002, 1.4964]], 1000, 200000)}
for name, (W, M, T, H) in EX.items():
    W, M = np.array(W, float), np.array(M, float)
    n = len(W); o = np.ones(n)
    P = (W, M, o, o, o / T, o / T)
    u, v, i1, i2, l1, l2 = facts(P)
    print(name, 'invasion numbers', i1, i2, 'growth rates', l1, l2)
    print('  E1: u', u, 'x', 1 - (1 + T) * u, ' E2: v', v, 'x', 1 - (1 + T) * v)
    for label, a, b, p, q in (('fresh, both at 1e-6', 1e-6 * o, 1e-6 * o, 0 * o, 0 * o),
                              ('E1, variant 2 at 1e-9', u, 1e-9 * o, T * u, 0 * o),
                              ('E2, variant 1 at 1e-9', 1e-9 * o, v, 0 * o, T * v)):
        r = solve_ivp(rhs, (0, H), np.r_[np.log(a), np.log(b), p, q], args=P, method='LSODA',
                      rtol=1e-10, atol=1e-12, t_eval=np.linspace(0, H, 100001))
        y = np.exp(r.y[:2 * n]); L = y[:, r.t > .8 * H]
        print('  ', label, '| smallest ever', y.min(), '| late min per city, variant 1', L[:n].min(1),
              'variant 2', L[n:].min(1), '| late max', L.max(1))
