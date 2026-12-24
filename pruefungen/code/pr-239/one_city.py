"""One city, original equations, all rates free (also nu > 0, muI != muR), pressure with 3 levels: search for mean h(y/y*) > mean h(phi)
with k = D0/D1 <= KMAX (exact decay rates).   Start at k <= 300, then lower k step by step as long as the gain stays above 1e-5.   usage: one_city.py MODE SEED SECONDS   MODE: free | nu0 | death (muS = muI, only immune die faster, nu > 0)"""
import sys, time, numpy as np
from scipy.optimize import minimize
gx, gw = np.polynomial.legendre.leggauss(8); e = np.r_[0, np.geomspace(1e-9, 1, 24)]
GR = np.concatenate([(a+b)/2+(b-a)/2*gx for a, b in zip(e[:-1], e[1:])]); GW = np.concatenate([(b-a)/2*gw for a, b in zip(e[:-1], e[1:])])
def small(a, b, c, d): t = a+d; D = a*d-b*c; return 2*D/(t+np.sqrt(max(t*t-4*D, 0)))
def ev(th):
    mS, mI, mR, nu, g, dl, F = np.exp(th[:7]); phi = np.exp(th[7:10]); w = np.exp(th[10:13]); w /= w.sum(); T = np.exp(th[13])
    r = g+mI; ee = dl+mR; zx = (g*F/r+nu)/ee; D1 = (mI*(ee)+g*mR)/1.; ga = dl*zx; L = mS+nu+F-ga        # x*=1
    if not L > 1e-9*(mS+nu+F): return None
    k = small(mS+nu, dl, nu, ee)/small(r, dl, g, ee)
    segs = []; P = np.eye(3); q = np.zeros(3); s = np.array([L, 0, 0])
    for f, tw in zip(phi, w*T):
        A = np.array([[-mS-nu-F*f, 0, ga], [r*f, -r, 0], [nu/zx, (g*F/r)/zx, -ee]]); l, V = np.linalg.eig(A); Vi = np.linalg.inv(V); xs = -np.linalg.solve(A, s)
        E = ((V*np.exp(l*tw))@Vi).real; segs.append((tw, l, V, Vi, xs)); P, q = E@P, E@q+(xs-E@xs)
    u = np.linalg.solve(np.eye(3)-P, q); tot = 0
    for tw, l, V, Vi, xs in segs:
        Y = (xs[:, None]+V@(np.exp(np.outer(l, GR*tw))*(Vi@(u-xs))[:, None])).real[1]; 
        if not (Y > 0).all(): return None
        tot += tw/T*(GW@(Y-np.log(Y))); u = (xs+V@(np.exp(l*tw)*(Vi@(u-xs)))).real
    return k, tot-(w@(phi-np.log(phi)))
lo = np.r_[[-3]*3, [-12], [-1]*3, [-14]*3, [-4]*3, -8]; hi = np.r_[[9]*3, [20], [20]*3, [2]*3, [0]*3, 4]
def ob(th, K):
    t = np.clip(th, lo, hi); r = None
    try: r = ev(t)
    except np.linalg.LinAlgError: pass
    if r is None or not np.isfinite(r[1]): return 10
    return -r[1] + 3*max(0, np.log(r[0]/K)) + .01*np.abs(th-t).sum()
mode, seed, sec = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]); rng = np.random.default_rng(seed); t0 = time.time(); best = (1e9, None); cnt = 0; ok = 0
def full(x):
    x = x.copy()
    if mode == 'nu0': x[3] = -30
    if mode == 'death': x[1] = x[0]; x[2] = np.logaddexp(x[0], x[2])  # muR = mu + eta
    return x
if mode == 'nu0': lo[3] = -31
g = lambda x, K: ob(full(x), K)
nm = lambda x, K, n: minimize(g, x, args=(K,), method='Nelder-Mead', options=dict(maxiter=n, adaptive=True))
while time.time()-t0 < sec:
    x = min((lo+(hi-lo)*rng.random(14) for _ in range(40)), key=lambda t: g(t, 300))
    if mode == 'death': x = np.log([1e-2, 1, 40, 3e8, 1e5, 3e7, 5e7, .92, .9, 1e-5, .4, .4, .2, .3/40])+.3*rng.normal(size=14)      # near the rates of net B
    r = nm(x, 300, 1200); cnt += 1
    if r.fun > -1e-4: continue
    ok += 1; K, fac = 300., .8; x = r.x
    while fac < .995 and time.time()-t0 < sec:
        r = min((nm(x+s*rng.normal(size=14), K*fac, 500) for s in (0, .1)), key=lambda r: r.fun)
        if r.fun < -1e-5: K *= fac; x = r.x
        else: fac = fac**.5
    if K < best[0]: best = (K, np.clip(full(x), lo, hi))
if best[1] is None: sys.exit("nothing")
v = ev(best[1]); x = np.exp(best[1]); print(f'{mode} seed {seed}: {cnt} starts, {ok} with gain at k = 300; smallest k {v[0]:.2f} gain {v[1]:.1e}; muS muI muR nu g d F', ' '.join(f'{a:.2e}' for a in x[:7]), 'phi', np.round(x[7:10], 4), 'w', np.round(x[10:13]/x[10:13].sum(), 3), 'T %.2g' % x[13])
