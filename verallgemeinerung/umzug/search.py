"""Search for an unstable equilibrium: gamma = 1, same delta in all cities, everybody moves at the same rates. No proof.
Usage: search.py N MOVE CONTACT 1/DELTA MMAX BETAMIN SECONDS SEED
MOVE: gen (any), bal (as many people from i to j as from j to i, any city sizes), sym (the same with equal sizes), ring (equal rate around a ring)
CONTACT: loc (infection only at home), all (any), rec (reciprocal: N_i W_ij = N_j W_ji)
The incidence J_i is a free parameter, so y, z, x and W follow without solving an equation. Maximised: Re/|lambda| over complex pairs.
One city, or equal cities, reach at best the 'base' value -sqrt(delta/(1+delta)). BETAMIN > 0 (loc only): every city needs beta_i >= BETAMIN."""
import os; os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np, sys, time
from scipy.optimize import minimize
n, mv, con = int(sys.argv[1]), sys.argv[2], sys.argv[3]; dl = 1/float(sys.argv[4]); mmax, bmin, T = map(float, sys.argv[5:8]); rng = np.random.default_rng(int(sys.argv[8]))
I = np.eye(n); D = lambda v: v[:, :, None]*I; iu = np.triu_indices(n, 1); iv = np.triu_indices(n); off = ~np.eye(n, dtype=bool)
km = {'gen': n*n-n, 'bal': len(iu[0])+n, 'sym': len(iu[0]), 'ring': 1}[mv]; kc = {'loc': 0, 'all': n*n, 'rec': len(iv[0])}[con]; N = n+1+km+kc
def build(p):
    B = len(p); J = np.exp(p[:, :n]); xm = 1/(1+np.exp(-p[:, n])); q = p[:, n+1:n+1+km]; w = p[:, n+1+km:]; L = np.zeros((B, n, n)); pop = np.ones((B, n))
    if mv == 'gen': L[:, off] = np.exp(q)
    elif mv == 'ring': L = np.exp(q)[:, :, None]*np.roll(I, 1, axis=0)[None]
    else:
        e = np.exp(q[:, :len(iu[0])]); L[:, iu[0], iu[1]] = e; L[:, iu[1], iu[0]] = e
        if mv == 'bal': pop = np.exp(q[:, len(iu[0]):]); L = L/pop[:, :, None]
    s = L.sum(2); L = L*np.minimum(1, mmax/s.max(1))[:, None, None]; P = L-D(L.sum(2))
    if mv == 'gen':
        A = np.swapaxes(P, 1, 2).copy(); A[:, -1, :] = 1; b = np.zeros((B, n, 1)); b[:, -1] = n; pop = np.abs(np.linalg.solve(A, b)[..., 0])+1e-300
    y = np.linalg.solve(I-P, J[..., None])[..., 0]; z = np.linalg.solve(dl*I-P, y[..., None])[..., 0]; t = (1-xm)/(y+z).max(1)
    y, z, J = (v*t[:, None] for v in (y, z, J)); x = 1-y-z; f = J/x
    if con == 'loc': W = D(f/y)
    elif con == 'all': th = np.exp(w).reshape(B, n, n); W = (f/th.sum(2))[:, :, None]*th/y[:, None, :]
    else:
        S = np.zeros((B, n, n)); S[:, iv[0], iv[1]] = np.exp(w); S[:, iv[1], iv[0]] = S[:, iv[0], iv[1]]; Bm = S*y[:, :, None]*y[:, None, :]; r = pop*f*y; d = np.ones_like(r)
        for _ in range(60): d = np.sqrt(d*r/np.einsum('bij,bj->bi', Bm, d))
        W = d[:, :, None]*S*d[:, None, :]/pop[:, :, None]; W = W*(f/np.einsum('bij,bj->bi', W, y))[:, :, None]
    A = np.zeros((B, 2*n, 2*n)); A[:, :n, :n] = D(x)@W-D(f)-I+P; A[:, :n, n:] = -D(f); A[:, n:, :n] = I; A[:, n:, n:] = P-dl*I
    return A, x, y, W, P, pop
def score(p):
    A, x, y, W, P, pop = build(p); ev = np.linalg.eigvals(A); ab = np.abs(ev); cx = np.abs(ev.imag) > 1e-7*ab
    s = np.where(cx, ev.real/ab, -9).max(1); s = np.where((~cx & (ev.real > 1e-9)).any(1), 1, s)
    if bmin > 0: s = s-10*np.maximum(0, bmin-np.einsum('bii->bi', W)).max(1)
    return np.where(np.isfinite(s), s, -9)
def fg(p):
    h = 1e-5; s = score(np.vstack([p+h*np.eye(N), p-h*np.eye(N), p[None]])); return -s[-1], -np.clip((s[:N]-s[N:2*N])/(2*h), -1e3, 1e3)
best = (-9, None); t0 = time.time(); runs = 0
while time.time()-t0 < T:
    q = rng.uniform(-7, 2, (256, N)); p = q[score(q).argmax()]; last = -9; runs += 1
    for k in range(12):
        r = minimize(fg, p, jac=True, method='L-BFGS-B', bounds=[(-9, 4)]*N, options=dict(maxiter=80)); v = -r.fun
        if v > best[0]: best = (v, r.x)
        if (v < last+1e-3 and k > 3) or time.time()-t0 > T: break
        last = max(v, last); p = np.clip(r.x+rng.normal(0, .5, N), -9, 4)
A, x, y, W, P, pop = build(best[1][None]); ev = np.linalg.eigvals(A[0]); m = ev[ev.real.argmax()]; g = lambda v: np.array2string(np.array(v), precision=3, suppress_small=False).replace('\n', '')
print(' '.join(sys.argv[1:]), f"| {runs} starts, best {best[0]:.4f}, base {-np.sqrt(dl/(1+dl)):.4f}, leading {m:.5f} | W_ii {g(np.diag(W[0]))} | {'UNSTABLE' if m.real > 0 else 'stable'}", flush=True)
