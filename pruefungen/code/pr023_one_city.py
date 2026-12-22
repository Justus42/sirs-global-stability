"""PR 23, attack on the one-city inequality  exp<ln x> <z/x> >= <z>  with periodic x(t).

x(t) is prescribed freely (exp of a trigonometric polynomial or a pulse train), the rest follows from the
linear part of the model by Fourier transform. k immune stages with rate k*delta each, infection waning from
the last one; k = 1 is the model of the conjecture. For k = 1 no violation may occur, for larger k the same
search has to find some (positive control). States need x <= 1, y >= 0, z_j >= 0; for k = 1 a second search
drops y >= 0, because the lemma never uses it.
D = exp<ln x> <z_k/x> / <z_k> - 1, reported as D / Var(ln x).
"""
import sys, time
import numpy as np
from scipy.optimize import minimize
N = 1024
def solve(lx, P, gam, dl, k):
    """lx: ln x on a uniform grid of one period P."""
    x = np.exp(lx)
    om = 2j*np.pi*np.fft.rfftfreq(N, P/N)
    a = k*dl
    T = 1/(om+a)
    stages = [gam*T*(a*T)**j for j in range(k)]
    yh = np.fft.rfft(1-x)/(1+sum(stages))
    y = np.fft.irfft(yh, N)
    z = [np.fft.irfft(yh*st, N) for st in stages]
    return x, y, z
def D(lx, P, gam, dl, k, need_y):
    x, y, z = solve(lx, P, gam, dl, k)
    lo = min(v.min() for v in z)
    if need_y: lo = min(lo, y.min())
    zk = z[-1]
    if zk.mean() <= 0: return np.nan, -1, 1
    v = lx.var()
    return np.exp(lx.mean())*np.mean(zk/x)/zk.mean()-1, lo, v
tt = np.arange(N)/N
def shape(p, M):
    """p -> (ln x, P, gamma, delta)"""
    c = p[:M]+1j*p[M:2*M]
    f = sum((c[m]*np.exp(2j*np.pi*(m+1)*tt)).real for m in range(M))
    lx = f - f.max() - np.exp(np.clip(p[2*M], -12, 3))      # x <= 1 always, distance to 1 free
    return lx, *np.exp(np.clip(p[2*M+1:2*M+4], -7, 7))
def cost(p, M, k, need_y):
    lx, P, g, d = shape(p, M)
    if lx.min() < -12: return 10+abs(lx.min())
    r, lo, v = D(lx, P, g, d, k, need_y)
    if not np.isfinite(r) or v < 1e-6: return 10.
    return (r/v if lo > 0 else 5-min(lo, 0)*10)
def search(k, need_y, starts, seed, M=4):
    rng = np.random.default_rng(seed); best = (9e9, None); neg = 0; valid = 0; cand = []
    for _ in range(starts):
        amp = 10**rng.uniform(-1.5, .4)
        p = np.concatenate([amp*rng.normal(size=2*M)/np.tile(np.arange(1, M+1), 2), [rng.uniform(-6, 1)],
                            [rng.uniform(-3, 5), rng.uniform(-3, 3), rng.uniform(-4, 3)]])
        c = cost(p, M, k, need_y)
        if c < 4.9: valid += 1; neg += c < -1e-9
        cand.append((c, tuple(p)))
    cand.sort()
    for c, p in cand[:12]:
        r = minimize(cost, p, args=(M, k, need_y), method='Nelder-Mead', options=dict(maxiter=2500, maxfev=2500, adaptive=True))
        if r.fun < best[0]: best = (r.fun, r.x)
    return valid, neg, best
if __name__ == '__main__':
    t0 = time.time(); ok = True
    for k, need_y, n in ((1, True, 40000), (1, False, 40000), (2, True, 20000), (3, True, 20000), (8, True, 20000)):
        v, neg, b = search(k, need_y, n, 100+k)
        lx, P, g, d = shape(b[1], 4)
        r, lo, var = D(lx, P, g, d, k, need_y)
        print(f"k={k} y>=0 required={need_y}: {v} admissible random curves, {neg} violations; optimised min D/Var(ln x) = {b[0]:.3e}"
              f"  (D={r:.2e}, x in [{np.exp(lx.min()):.2g},{np.exp(lx.max()):.2g}], P={P:.2g}, gamma={g:.2g}, delta={d:.2g}, min state {lo:.1e})", flush=True)
        ok &= (b[0] > -1e-7 and neg == 0) if k == 1 else (b[0] < -1e-3 if k >= 3 else True)
    print(f"RESULT {'as expected' if ok else 'PROBLEM'}, {time.time()-t0:.0f} s"); sys.exit(not ok)
