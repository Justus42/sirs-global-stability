"""Pull request 396: identity (4) symbolically (exact), and an adversarial float search for Rcal < 0 (hint only).
Rcal is computed from its definition ln s - u(1-1/s) - N, NOT from the right-hand side of (4)."""
import numpy as np, sympy as sp
from scipy.optimize import differential_evolution
from multiprocessing import Pool
# --- identity (4): three groups, one of them with D = 0 (u = v); logs are independent symbols, so this is polynomial algebra
v, be, w1, w2, k1, k2, x1, x2, l1, l2, lv, ls = sp.symbols('v beta w1 w2 k1 k2 x1 x2 l1 l2 lv ls')   # k = 1/gamma, l = ln x
w0 = 1 - w1 - w2; gr = [(w0, 0, v, lv), (w1, k1, x1, l1), (w2, k2, x2, l2)]
u = sum(w * x for w, k, x, l in gr); G = sum(w * k * (x - 1) for w, k, x, l in gr); s = 1 + be * (1 - v - G)
N = be * sum(w * (1 + k) * l * (v - x) for w, k, x, l in gr) - be * G * (v - u)
left = ls - u * (1 - 1 / s) - N
right = u * (s - 1) ** 2 / s - (s - 1 - ls) + be * sum(w * (1 + k) * (v * (x - 1 - l) + x * l - x + 1) for w, k, x, l in gr)
print('identity (4), 3 groups, left - right simplifies to', sp.simplify(sp.together(left - right)))

def Rcal(p, X, L, m):
    """m groups plus one with D = 0; returns Rcal scaled by the squared distance from equilibrium"""
    w = np.exp(p[:m + 1] - p[:m + 1].max()); w /= w.sum(); k = np.r_[0, np.exp(p[m + 1:2 * m + 1])]
    T = w @ (1 + k)
    if (1 + k).max() > L * T: return 10 + np.log((1 + k).max() / (L * T))
    be = X * p[-1] / T; x = np.exp(p[2 * m + 1:3 * m + 2]); vv = x[0]
    uu = w @ x; g = (w * k) @ (x - 1); ss = 1 + be * (1 - vv - g)
    if ss <= 1e-12: return 10 - ss
    n = be * (w * (1 + k)) @ (np.log(x) * (vv - x)) - be * g * (vv - uu)
    r = np.log(ss) - uu * (1 - 1 / ss) - n
    return r / (min((ss - 1) ** 2, 1) + be * (w * (1 + k)) @ np.minimum((x - 1) ** 2, 1) + 1e-9)
def run(a):
    X, L, m, seed = a
    bd = [(-9, 0)] * (m + 1) + [(-4, 9)] * m + [(-8, 4)] * (m + 1) + [(.02, 1)]
    o = differential_evolution(Rcal, bd, args=(X, L, m), seed=seed, maxiter=1500, popsize=12, tol=1e-12, polish=False)
    return o.fun
if __name__ == '__main__':
    with Pool(4) as P:
        for X, L, note in ((1, 8, ''), (.5, 20, ''), (.25, 50, ''), (1, 1e6, ' control without (Lambda)'), (4, 1.3, ' control R0 = 5')):
            r = P.map(run, [(X, L, m, s) for m in (1, 2) for s in range(8)])
            print('R0 <= %g, Lambda = %g%s: smallest scaled Rcal in 16 global searches %+.3e' % (1 + X, L, note, min(r)), flush=True)
