"""Search for violations of (*)  ln<F> + <ln S> - ln<J> >= 0  in the open cases of conjecture 8 (float, hint only).
Independent of mixsearch.py/focus.py: no convolution grid, no band-limited F. F is piecewise constant (2 to 4 pieces, any lengths
and levels), the periodic solution of the compartment equations is computed exactly piece by piece (eigenvalues), <F> and <J> = <y>
are exact, only <ln S> uses Gauss-Legendre nodes on a ladder graded towards both ends of every piece.
Groups: y' = S F - y,  z_k' = w_k y - g_k z_k,  S = 1 - y - sum z_k. Printed q = value / (ln<S> - <ln S>); q < 0 is a violation.
Control 'erl2': protection of two equal stages (shape 2 > 1), must be violated. Usage: ode_search.py STARTS SMIN
(SMIN: only states with S > SMIN, so that the search does not run off to the trivial limit F -> infinity, q -> 0+)"""
import sys, numpy as np
from scipy.optimize import minimize
from scipy.linalg import expm
from multiprocessing import Pool
SMIN = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-8
gx, gw = np.polynomial.legendre.leggauss(8)
half = np.r_[0, np.geomspace(1e-7, .5, 15)]; ed = np.r_[half, 1 - half[-2::-1]]
TN = ((ed[1:] + ed[:-1])[:, None] / 2 + np.diff(ed)[:, None] / 2 * gx).ravel(); TW = (np.diff(ed)[:, None] / 2 * gw).ravel()
# smallest value reported by mixsearch.py: weights .193, .807 at rates 2.396e-3, 38.02 (group D = 0 gets weight 1e-9); only F is optimised
CASE = np.r_[np.log(.193e9), np.log(.807e9), np.log(2.396e-3), np.log(38.02)]
def system(kind, p):
    """constant part A0 (without infection) of the linear system for x = (y, z)"""
    if kind == 'erl2':
        g = np.exp(p[0]); A = np.array([[-1., 0, 0], [1, -g, 0], [0, g, -g]]); return A, 1 + 2 / g
    if kind == 'case': p = CASE
    m = len(p) // 2 + 1; w = np.exp(np.r_[0, p[:m - 1]]); w /= w.sum(); g = np.exp(p[m - 1:])       # group 0: D = 0
    A = np.zeros((m, m)); A[0, 0] = -1
    for i in range(1, m): A[i, 0] = w[i]; A[i, i] = -g[i - 1]
    return A, 1 + (w[1:] / g).sum()
def measure(A0, d, F, direct=False):
    n = len(A0); one = np.ones(n); e0 = np.eye(n)[0]; L = d.sum(); mats = []
    Phi = np.eye(n + 1)
    for di, Fi in zip(d, F):
        M = np.zeros((n + 1, n + 1)); M[:n, :n] = A0 - Fi * np.outer(e0, one); M[0, n] = Fi
        mats.append(M); Phi = expm(M * di) @ Phi
    x0 = np.linalg.solve(np.eye(n) - Phi[:n, :n], Phi[:n, n]); X = np.r_[x0, 1]; lnS = 0; yint = 0; Sint = 0; lo, hi = 9, 0
    for M, di in zip(mats, d):
        if direct: V = np.array([expm(M * di * t) @ X for t in TN])
        else:
            lam, U = np.linalg.eig(M); c = np.linalg.solve(U, X.astype(complex)); V = np.real((np.exp(np.outer(TN * di, lam)) * c) @ U.T)
        S = 1 - V[:, :n].sum(1)
        if S.min() <= SMIN: return 9. + 1e-3 / (S.min() + 1e-3 if S.min() > 0 else 1e-3), 0, 0, 0     # below 1e-8 rounding decides
        lnS += di * TW @ np.log(S); yint += di * TW @ V[:, 0]; Sint += di * TW @ S; lo = min(lo, S.min()); hi = max(hi, S.max()); X = expm(M * di) @ X
    Fm = d @ F / L; Jm = yint / L; D = np.log(Sint / L) - lnS / L
    return (np.log(Fm) + lnS / L - np.log(Jm)) / D if D > 1e-6 else 9., lo, hi, Fm / Jm
def unpack(p, kind, m, k):
    np_ = 1 if kind == 'erl2' else 2 * (m - 1)
    return p[:np_], np.exp(p[np_:np_ + k]), np.exp(p[np_ + k:np_ + 2 * k])
def obj(p, kind, m, k):
    if np.any(np.abs(p) > 12): return 20. + np.abs(p).max()
    a, d, F = unpack(p, kind, m, k)
    try: return measure(system(kind, a)[0], d, F)[0]
    except np.linalg.LinAlgError: return 9.
def run(a):
    kind, seed = a; r = np.random.default_rng([seed, len(kind)]); m = r.integers(2, 4); k = r.integers(2, 5)
    if kind == 'erl2': m = 3; a0 = [r.uniform(-4, 1)]
    elif kind == 'case': m = 3; a0 = np.zeros(4)
    elif kind == 'rare': m = 2 + (seed % 2); a0 = np.r_[np.log(r.uniform(.002, .3)), r.normal(0, 1, m - 2), r.uniform(-9, -3), r.uniform(-1, 6, m - 2)]
    else: a0 = np.r_[r.normal(0, 2, m - 1), r.uniform(-7, 5, m - 1)]
    p = np.r_[a0, r.uniform(-4, 5, k), r.uniform(-6, 7, k)]
    for _ in range(3): o = minimize(obj, p, args=(kind, m, k), method='Nelder-Mead', options=dict(maxiter=500 * len(p) // 4, adaptive=True, xatol=1e-5, fatol=1e-8)); p = o.x
    a, d, F = unpack(p, kind, m, k); A, T = system(kind, a)
    try: q, lo, hi, R0 = measure(A, d, F); q2 = measure(A, d, F, True)[0]
    except np.linalg.LinAlgError: q = q2 = 9.; lo = hi = R0 = 0
    return q, q2, lo, hi, R0, T, m, np.round(a, 2), d, F
if __name__ == '__main__':
    n = int(sys.argv[1])
    with Pool(4) as P:
        for kind in ('erl2', 'rare', 'mix', 'case'):
            R = sorted((x for x in P.imap_unordered(run, [(kind, s) for s in range(n)], chunksize=2) if x[0] < 9), key=lambda x: x[0])
            print('%s: %d runs, violations (q < -1e-6, confirmed by matrix exponential): %d' % (kind, len(R), sum(x[0] < -1e-6 and x[1] < -1e-6 for x in R)))
            for q, q2, lo, hi, R0, T, m, a, d, F in R[:5]:
                print('   q = %+.5f / %+.5f  S %.2g..%.2g  R0 = %.3g  T = %.3g  log(weights, rates) %s  lengths %s  F %s' % (q, q2, lo, hi, R0, T, a, np.array2string(d, precision=3), np.array2string(F, precision=3)), flush=True)
