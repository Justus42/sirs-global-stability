"""Pull request 400: identity (4) and the logarithm bound of Lemma 6 symbolically (exact), and an adversarial float search for
Rcal < 0 (hint only). Rcal is computed from its definition ln s - u(1-1/s) - N with N from (3), NOT from the right-hand side of (4)."""
import numpy as np, sympy as sp
from scipy.optimize import differential_evolution
from multiprocessing import Pool
def symbolic():
    v, be, w1, w2, k1, k2, x1, x2, l1, l2, lv, ls = sp.symbols('v beta w1 w2 k1 k2 x1 x2 l1 l2 lv ls')   # k = 1/gamma, l = ln x
    gr = [(1 - w1 - w2, 0, v, lv), (w1, k1, x1, l1), (w2, k2, x2, l2)]
    u = sum(w * x for w, k, x, l in gr); G = sum(w * k * (x - 1) for w, k, x, l in gr); s = 1 + be * (1 - v - G)
    N = be * sum(w * l * (v - x) for w, k, x, l in gr) + be * sum(w * k * (x - 1) * (v - x) for w, k, x, l in gr) - be * G * (v - u)
    right = u * (s - 1) ** 2 / s - (s - 1 - ls) + be * sum(w * (v * (x - 1 - l) + x * l - x + 1) + w * k * (x - 1) ** 2 for w, k, x, l in gr)
    print('identity (4), 3 groups, left - right simplifies to', sp.simplify(sp.together(ls - u * (1 - 1 / s) - N - right)))
    q = sp.symbols('q', positive=True); D = 6 + 6 * q + q ** 2
    print('derivative of ln(1+q) - 3q(2+q)/(6+6q+q^2) minus q^4/((1+q)(6+6q+q^2)^2) simplifies to',
          sp.simplify(1 / (1 + q) - sp.diff(3 * q * (2 + q) / D, q) - q ** 4 / ((1 + q) * D ** 2)))
def Rcal(p, X, L, m):
    """m groups plus one with D = 0; Rcal scaled by the squared distance from equilibrium"""
    w = np.exp(p[:m + 1] - p[:m + 1].max()); w /= w.sum(); k = np.r_[0, np.exp(p[m + 1:2 * m + 1])]
    T = w @ (1 + k)
    if (1 + k).max() > L * T: return 10 + np.log((1 + k).max() / (L * T))
    be = X * p[-1] / T; x = np.exp(p[2 * m + 1:3 * m + 2]); v = x[0]; u = w @ x; G = (w * k) @ (x - 1); s = 1 + be * (1 - v - G)
    if s <= 1e-12: return 10 - s
    N = be * w @ ((np.log(x) + k * (x - 1)) * (v - x)) - be * G * (v - u)
    return (np.log(s) - u * (1 - 1 / s) - N) / (min((s - 1) ** 2, 1) + be * (w * (1 + k)) @ np.minimum((x - 1) ** 2, 1) + 1e-9)
def run(a):
    X, L, m, seed = a; bd = [(-9, 0)] * (m + 1) + [(-4, 9)] * m + [(-8, 4)] * (m + 1) + [(.02, 1)]
    return differential_evolution(Rcal, bd, args=(X, L, m), seed=seed, maxiter=1500, popsize=12, tol=1e-12, polish=False).fun
if __name__ == '__main__':
    symbolic()
    with Pool(4) as P:
        for X, L, note in ((2, 8, ''), (1, 20, ''), (.5, 80, ''), (.25, 300, ''), (2, 12, ' control, Lambda too large'), (1, 40, ' control, Lambda too large'), (6, 1.3, ' control, R0 = 7')):
            r = P.map(run, [(X, L, m, s) for m in (1, 2) for s in range(8)])
            print('R0 <= %g, Lambda = %g%s: smallest scaled Rcal in 16 global searches %+.3e' % (1 + X, L, note, min(r)), flush=True)
