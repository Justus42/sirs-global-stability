"""How far does the storage function of SATZ.md reach? (floating point, grid; hint only)
Generalisation: the whole averaged term N in (4) multiplied by kappa. Needed: kappa*B + A >= 0 at all states, with
A = u e(s) + (1-u) ln s, B = -(1-u)(s-1) + beta*sum tau (v a + b). Mixtures reduced by Jensen to (u, t), t = theta-average of u_g.
Printed: admissible interval of kappa ('--' if empty) for X = R0-1 and Lambda = longest/mean duration."""
import numpy as np
a = lambda x: x - 1 - np.log(x); b = lambda x: x * np.log(x) - x + 1; e = lambda s: np.log(s) - 1 + 1 / s
def interval(X, lam):
    """t is computed from (s, u, v), so that the thin sets v = 0 and M = Lambda*T*u are hit also for large theta"""
    low, high = -np.inf, np.inf
    for th in (1e-3, .1, .3, 1, 3, 10, 100, 1e4):
        be = X / (1 + th)
        s = np.unique(np.r_[np.geomspace(1e-5, .9, 60), 1 - np.geomspace(1e-3, .1, 15), 1 + np.geomspace(1e-3, 1, 50) * X])
        v = np.r_[0, np.geomspace(1e-3, 3, 25), np.geomspace(4, 1e4, 15)]
        S, V = np.meshgrid(s, v, indexing='ij'); Q = 1 - ((S - 1) / be - (1 - V)) / th; ok = Q > 0; S, V, Q = S[ok], V[ok], Q[ok]
        umin = np.maximum(th * Q / (lam * (1 + th) - 1), 1e-6)                 # from u + th*t <= lam*(1+th)*u
        for f in np.r_[1, 1 + np.geomspace(1e-3, 1, 12), np.geomspace(2.3, 1e3, 25)]:
            U = umin * f
            A = U * e(S) + (1 - U) * np.log(S); B = -(1 - U) * (S - 1) + be * (V * a(U) + b(U) + th * (V * a(Q) + b(Q)))
            P, M = B > 1e-12, B < -1e-12
            if P.any(): low = max(low, (-A[P] / B[P]).max())
            if M.any(): high = min(high, (A[M] / -B[M]).min())
    return low, high
for X in (.25, .5, 1, 1.5, 2, 3, 4, 5, 10):
    print('R0 = %-5g' % (1 + X), *('Lambda=%g: %s' % (l, '[%.2f, %.2f]' % r if r[0] <= r[1] + 1e-9 else '--'.ljust(12)) for l in (1.2, 1.5, 2, 3, 4, 5, 8, 20) for r in (interval(X, l),)), sep='  ', flush=True)
