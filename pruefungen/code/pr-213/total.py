"""Plain (unweighted) number of infections of the invading variant, linearized at the resident equilibrium.
The derivative at t=0 for infections in city j only is (column sum j of diag(x)A) - 1.  Exact enclosures of x."""
import sys; sys.path.insert(0, sys.argv[1])
from exact import EX, fr, single
import numpy as np
W, M = fr(EX['D']['W']), fr(EX['D']['M'])
for name, res, inv in (('variant 2 into e1', W, M), ('variant 1 into e2', M, W)):
    lo, hi = single(res); n = 3
    c = [(sum((1-hi[i])*inv[i][j] for i in range(n))-1, sum((1-lo[i])*inv[i][j] for i in range(n))-1) for j in range(n)]
    print(name, 'growth rate of the plain total, start in city j only:', [(round(float(a), 5), round(float(b), 5)) for a, b in c])
    A = np.array([[float(1-lo[i])*float(inv[i][j]) for j in range(n)] for i in range(n)])-np.eye(n)
    w, L = np.linalg.eig(A.T); k = w.real.argmax(); l = abs(L[:, k].real)
    print('   k =', w[k].real, ' weights w =', l/l.max())
    E, V = np.linalg.eig(A); Vi = np.linalg.inv(V)
    for j in range(n):
        y = [(V@np.diag(np.exp(E*t))@Vi)[:, j].real.sum() for t in np.linspace(0, 60, 6001)]
        print('   city', j+1, 'smallest total', round(min(y), 4), 'back above start after t =', next((round(i/100, 2) for i in range(1, 6001) if y[i] > 1 and min(y[:i+1]) < 1), 0 if min(y) >= 1 else None))
