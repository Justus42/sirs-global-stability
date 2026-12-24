"""Second route to k_c, no envelope and no slow limit: one SIRS city in its original equations (muI = muR = 1, muS = k, nu = 0, all other
rates free) under a two-level periodic pressure; the periodic response is computed exactly by eigenvalues.
Searches the smallest k with  mean h(y/y*) > mean h(phi).  The search ends at the bound gamma = e^18 of the allowed box (towards
the slow limit), so the value it prints is limited by that bound; it is not an interior minimum."""
import sys, time
import numpy as np
from scipy.optimize import minimize
_x, _w = np.polynomial.legendre.leggauss(8); _e = np.r_[0, np.geomspace(1e-8, 1, 28)]
GR = np.concatenate([(a+b)/2+(b-a)/2*_x for a, b in zip(_e[:-1], _e[1:])]); GW = np.concatenate([(b-a)/2*_w for a, b in zip(_e[:-1], _e[1:])])
def gain(th, k):
    lg, lr, lF, ld, lT, lh, ll = th; g = np.exp(lg); dl = g*np.exp(lr); F = g*np.exp(lF); d = 1/(1+np.exp(-ld)); T = np.exp(lT)
    hi, lo = np.exp(lh), np.exp(min(ll, lh)); r = g+1; e = dl+1; B = F*g*dl/(r*e); s = np.array([k+F-B, 0, 0]); seg = []
    for f, t in ((hi, d*T), (lo, (1-d)*T)):      # p' = k(1-p) - F(p f - 1) + B(u-1), v' = r(p f - v), u' = e(v - u)
        L = np.array([[-k-F*f, 0, B], [r*f, -r, 0], [0, e, -e]]); w, V = np.linalg.eig(L); seg.append((t, w, V, np.linalg.inv(V), -np.linalg.solve(L, s)))
    def end(c): t, w, V, Vi, xs = c; P = ((V*np.exp(w*t))@Vi).real; return P, (xs - P@xs).real
    P1, q1 = end(seg[0]); P2, q2 = end(seg[1]); y = np.linalg.solve(np.eye(3)-P2@P1, P2@q1+q2); tot = 0
    for t, w, V, Vi, xs in seg:
        Y = (xs[:, None]+V@(np.exp(np.outer(w, GR*t))*(Vi@(y-xs))[:, None])).real[1]
        if not np.all(Y > 0): return -1e9
        tot += t*(GW@(Y-np.log(Y))); y = (xs + V@(np.exp(w*t)*(Vi@(y-xs)))).real
    return tot/T - (d*hi+(1-d)*lo) + d*np.log(hi)+(1-d)*np.log(lo)
if __name__ == "__main__":
    x = np.array([18., 0, np.log(24), 1.6, -7, np.log(.92), -12])
    print('pressure as in the slow limit:', ' '.join(f'k={k}: {gain(x, k):+.4f}' for k in (20, 22, 23, 24, 30)))
    rng = np.random.default_rng(int(sys.argv[1])); lo = np.array([-1, -6, -6, -4, -8, -3, -14.]); hi = np.array([18, 6, 6, 4, 4, 3, 0.]); t0 = time.time(); best = 1e9
    obj = lambda th, k: -gain(np.clip(th, lo, hi), k); nm = dict(method='Nelder-Mead')
    while time.time()-t0 < 45:
        k = 200.; r = minimize(obj, lo+(hi-lo)*rng.random(7), args=(k,), options=dict(maxiter=400, adaptive=True), **nm)
        if r.fun > -1e-6: continue
        x = r.x; fac = .9
        while fac < .9985 and time.time()-t0 < 45:
            r = minimize(obj, x, args=(k*fac,), options=dict(maxiter=700, adaptive=True), **nm)
            if r.fun < -1e-6: k *= fac; x = r.x
            else: fac = fac**.5
        if k < best:
            best = k; q = np.exp(np.clip(x, lo, hi)); print(f'start {sys.argv[1]}: smallest k with gain {k:.3f}   gamma/muS {q[0]/k:.3g} delta/gamma {q[1]:.3g} F*/gamma {q[2]:.3g} on {100*q[3]/(1+q[3]):.0f} % T muS {q[4]*k:.3g} levels {q[5]:.3g} {q[6]:.1e}', flush=True)
