"""Single runs that stood out in angriff.py (floating point, hints only)."""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from angriff import draw, rhs

np.set_printoptions(precision=4, linewidth=150)
for seed, mode, H in ((3000099, 'attack', None), (4000051, 'knapp', 4e6), (3000023, 'attack', 7e5)):
    P, (u, v, i1, i2, l1, l2), eps = draw(np.random.default_rng(seed), mode)
    W, M, g1, g2, d1, d2 = P
    n = len(u); H = H or 400 / min(1, abs(l1), abs(l2), d1.min(), d2.min())
    print('seed', seed, 'invasion', i1, i2, 'growth', l1, l2, 'horizon', H)
    print(' W', W.round(3).tolist(), ' M', M.round(3).tolist(), '\n g1', g1, 'g2', g2, 'g1/d1', g1 / d1, 'g2/d2', g2 / d2)
    for a, b, p, q in ((.5 * np.ones(n), 1e-9 * np.ones(n), .4 * np.ones(n), 0 * u), (1e-3 * u, v, 0 * u, g2 * v / d2)):
        for method, tol in (('LSODA', 1e-10), ('BDF', 1e-7)):
            r = solve_ivp(rhs, (0, H), np.r_[np.log(a), np.log(b), p, q], args=P, method=method, rtol=tol,
                          atol=1e-12, t_eval=np.linspace(0, H, 40001))
            A, B = np.logaddexp.reduce(r.y[:n]), np.logaddexp.reduce(r.y[n:2 * n])
            c = np.arange(0, 40000, 5000)
            print('  ', method, r.success, 'ln total of variant 1, eight equal time slices: min', np.minimum.reduceat(A, c)[:8].round(1),
                  'max', np.maximum.reduceat(A, c)[:8].round(1))
            print('      variant 2: min', np.minimum.reduceat(B, c)[:8].round(1), 'max', np.maximum.reduceat(B, c)[:8].round(1))
