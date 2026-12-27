"""Attack on LeastVariation: a linear program. Among all distributions on a grid in [0, X] with mean 1 and
E sin(w x) >= 0 for w on a grid, find the least E x^2. The claim is that it cannot be below pi^2/8 (up to the finite grid of w)."""
import numpy as np
from scipy.optimize import linprog
print("pi^2/8 =", np.pi**2/8, " least variation", np.sqrt(np.pi**2/8 - 1))
for X, nx, W, nw in ((4, 801, 40, 400), (4, 1601, 80, 1200), (10, 2001, 60, 1200)):
    x = np.linspace(0, X, nx); w = np.linspace(W/nw, W, nw)
    r = linprog(x**2, A_ub=-np.sin(np.outer(w, x)), b_ub=np.zeros(nw), A_eq=np.vstack([np.ones(nx), x]), b_eq=[1, 1], method='highs')
    print(f"grid x to {X} ({nx}), w to {W} ({nw}): least E x^2 = {r.fun:.6f}, largest x used {x[r.x > 1e-9].max():.3f} (pi^2/4 = {np.pi**2/4:.3f})")
r = linprog(x**2, A_ub=-np.sin(np.outer(w, x)), b_ub=np.full(nw, .05), A_eq=np.vstack([np.ones(nx), x]), b_eq=[1, 1], method='highs')
print(f"control, condition loosened by 0.05: {r.fun:.6f}")
z = np.linspace(0, 1, 200001); f = np.pi*(1 - z)*np.sin(np.pi*z); I = lambda g: np.trapezoid(g*f, z)
print("extremal density: mass %.6f, mean*pi^2/4 %.6f, E z^2*pi^2/2 %.6f" % (I(1 + 0*z), I(z)*np.pi**2/4, I(z*z)*np.pi**2/2))
print("  formula for s(w), largest error:", max(abs(I(np.sin(w*z)) - 2*np.pi**2*w*(1 + np.cos(w))/(np.pi**2 - w*w)**2) for w in (.5, 2, 3, 4, 9.5, 20)))
