"""Reviewer's program 3: contraction factor q of the level inside each window (intervals, cells).
Exposures x, y/400, z in stages 1, 3, 6 vary independently in [L, U]; q bounds the sum of |partial derivatives|
of P/40 + 4 Q. q < 1 gives convergence and stability inside the window."""
import numpy as np
from bounds import I, exp, PAD
A = lambda v: I(np.where((v.lo <= 0) & (v.hi >= 0), 0, np.minimum(abs(v.lo), abs(v.hi))), np.maximum(abs(v.lo), abs(v.hi)))
e = float(np.exp(-8)); n = 120
for L, U in ((1/50, 1/20), (3., 5.)):
    g = np.linspace(L, U, n + 1); c = lambda sh: I(g[:-1].reshape(sh), g[1:].reshape(sh))
    x, y, z = c((-1, 1, 1)), 400*c((1, -1, 1)), c((1, 1, -1)); ex, ey, ez = exp(-x), exp(-y), exp(-z)
    s = (1 - e)**2
    S = ex*ey + s*(1 - ex)
    Px, Py = ex*(ey - (1 - e)), ex*ey                      # P = e(1-ex) + ex(1-ey)
    Sx, Sy = ex*(s - ey), -(ex*ey)
    q = A(Px*(1/40) + 4*(e*Px + Sx*(1 - ez))) + 400*A(Py*(1/40) + 4*(e*Py + Sy*(1 - ez))) + 4*A(S*ez)
    print(f'window [{L}, {U}]: q <= {q.hi.max():.4f}')
