"""Floating-point test of the theorem itself: iterate the map Phi of section 7 for the full model.

The theorem is for K >= 1e32. Here K = 1e6 to 1e12, so this is a plausibility test, not a proof.
Unknowns are u, P and the fast parts divided by eps, equations (2.1) to (2.5) (checked in model_exact.py).
Part 2 puts the fixed point back into x, y, z and integrates the equations of Statement.lean for K = 1e6.
Needs /tmp/wave140.npz from wave_conditions.py."""
import numpy as np, sys
from multiprocessing import Pool
from scipy.integrate import solve_ivp
from scipy.sparse import coo_matrix
n = 200; m, c = 399/2000, 2847/10**6; i = np.arange(n); pr = (i - 1) % n
d = np.load('/tmp/wave140.npz'); X, tau0, V, h1 = d['X'], float(d['tau']), d['V'], d['h1']
import wave_conditions as wc
l = wc.h(X).astype(float); w = wc.w
A = np.linalg.inv(np.block([[V - wc.Rm, h1[:, None]], [l[None], np.zeros((1, 1))]]))
B = np.r_[np.full(n, 20.), np.full(n, 15.), np.full(n, 50.), np.full(n, 60.)]          # (3.1)
Bd = np.r_[np.full(n, 2000.), np.full(n, 1100.), np.full(n, 3700.), np.full(n, 4000.)]  # (4.1)

def flow(K, xi, tau, f):
    e = 1/K; F2m = K/(2*m)
    def rhs(s, S):
        u, P, y, w_, g, k = S.reshape(6, n); v = u + e*w_; Vv = P*v + e*g; ph = Vv[pr]; p = (e*y + u)/ph; U = Vv + e*k
        fP = c*(1 - P*v) + e*(1 - P - P*v + U)
        return tau*np.r_[w_, fP, K*(-ph*y/(2*m)*K + K*(ph - e*y - u) + ph*(1 - u) - p*g[pr] - w_),
                         K*(y - 2*w_), K*(-g - v*fP - P*(y - w_)), K*(g - k)]
    def jac(s, S):
        S = S.copy(); f0 = rhs(s, S); r = []                                     # coloured differences: couplings j, j-1
        for blk in range(6):
            for col in range(2):
                dS = np.zeros(6*n); idx = blk*n + np.arange(col, n, 2); hh = 1e-6*np.maximum(1, np.abs(S[idx])); dS[idx] = hh
                df = (rhs(s, S + dS) - rhs(s, S - dS)).reshape(6, n)/2
                step = dS.reshape(6, n)[blk]
                for q in range(6):
                    own = np.arange(col, n, 2); r.append((q*n + own, blk*n + own, df[q, own]/step[own]))
                    nx = (own + 1) % n; r.append((q*n + nx, blk*n + own, df[q, nx]/step[own]))
        a, b, x = (np.concatenate(t) for t in zip(*r)); return coo_matrix((x, (a, b)), (6*n, 6*n)).tocsc()
    S = solve_ivp(rhs, (0, 1), np.r_[np.exp(xi[:n]), np.exp(xi[n:]), f], method='Radau', jac=jac, rtol=1e-11, atol=1e-13)
    assert S.success; E = S.y[:, -1]
    return np.r_[np.log(E[:n]), np.log(E[n:2*n])], E[2*n:], np.abs(S.y[2*n:]/B[:, None]).max()
def rot(f, s): return np.roll(f.reshape(-1, n), s, axis=1).ravel()
def Phi(K, xi, tau, f):
    Y, f1, mx = flow(K, xi, tau, f); step = A@np.r_[Y - wc.R(xi), l@(xi - X)]
    return xi - step[:-1], tau - step[-1], rot(f1, -1), mx
def D(K, a, b): return max(np.max(np.abs(a[0]-b[0])/w), abs(a[1]-b[1]), np.max(np.abs(a[2]-b[2])/Bd)/K*K**.5)   # f is divided by eps

def part1(K):
    rng = np.random.default_rng(int(np.log10(K))); out = [f'K = {K:.0e}:']
    a = (X, tau0, B*np.sign(rng.uniform(-1, 1, 4*n))); amp = 1e-6
    b = (X + amp*w*np.sign(rng.uniform(-1, 1, 2*n)), tau0 + amp, B*np.sign(rng.uniform(-1, 1, 4*n)))
    for it in range(4):
        d0 = D(K, a, b); a1, b1 = Phi(K, *a), Phi(K, *b); d1 = D(K, a1, b1)
        out.append(f'  distance {d0:.2e} -> {d1:.2e}; largest fast part / bound {max(a1[3], b1[3]):.3f}; step of a {D(K, a, a1):.1e}')
        a, b = a1[:3], b1[:3]
    out.append(f'  fixed point: tau - tau_limit = {a[1]-tau0:.2e}, |xi - Xbar(0)| = {np.max(np.abs(a[0]-X)/w):.2e}, times K: {np.max(np.abs(a[0]-X)/w)*K:.0f}')
    return K, a, '\n'.join(out)
def part2(K, fix):
    """x, y, z of Statement.lean with the rates of the table, start at the fixed point"""
    xi, tau, f = fix; e = 1/K; u, P = np.exp(xi[:n]), np.exp(xi[n:]); y, w_, g, k = f.reshape(4, n)*e
    v = u + w_; Vv = P*v + g; U = Vv + k; p = (y + u)/Vv[pr]; F = K*K/(2*m)
    r = {k_: np.r_[np.full(n, a), np.full(n, b)] for k_, a, b in (
        ('muS', K, 1/K), ('ga', K - m/K, K/2), ('muI', m/K, K/2), ('de', K*(K**2-2*m)/(K**2-m), 2*K/(c*K+1)),
        ('muR', K*m/(K**2-m), K*(c*K-1)/(c*K+1)), ('x', K/(K+1), 1/(1+c*K)), ('F', F, c+1/K))}
    ys = r['x']*r['F']/K; zs = r['ga']*ys/K; W = r['F']/ys[np.r_[n+pr, i]]; src = np.r_[n+pr, i]; N = 2*n; I = np.arange(N)
    sc = np.r_[r['x'], ys, zs]
    def rhs(t, S):
        x, y, z = (S*sc).reshape(3, N); inf = x*W*y[src]
        return np.r_[r['muS']*(1-x) + r['de']*z - inf, inf - (r['ga']+r['muI'])*y, r['ga']*y - (r['de']+r['muR'])*z]/sc
    def jac(t, S):
        x, y, z = (S*sc).reshape(3, N); q = [(I, I, -r['muS'] - W*y[src]), (I, 2*N+I, r['de']*np.ones(N)), (I, N+src, -x*W),
            (N+I, I, W*y[src]), (N+I, N+src, x*W), (N+I, N+I, -(r['ga']+r['muI'])), (2*N+I, N+I, r['ga']), (2*N+I, 2*N+I, -(r['de']+r['muR']))]
        a, b, v_ = (np.concatenate(t_) for t_ in zip(*q)); return coo_matrix((v_*sc[b]/sc[a], (a, b)), (3*N, 3*N)).tocsc()
    S0 = np.r_[p, P, v, Vv, u, U]; S = solve_ivp(rhs, (0, 3*tau), S0, method='Radau', jac=jac, t_eval=[tau, 2*tau, 3*tau], rtol=1e-10, atol=1e-12)
    out = [f'original x, y, z, K = {K:.0e}: start positive: {bool((S0 > 0).all())}, largest rate of change of the immune part {np.abs(rhs(0, S0)[2*N:]).max():.2f}']
    for q in range(3): out.append(f'  after {q+1} periods: largest |state - rotated start| = {np.abs(S.y[:, q] - rot(S0, q+1)).max():.1e}, against unrotated start {np.abs(S.y[:, q] - S0).max():.2f}')
    return '\n'.join(out)
if __name__ == '__main__':
    with Pool(4) as pool:
        res = pool.map(part1, [1e6, 1e8, 1e10, 1e12], chunksize=1)
    for r_ in res: print(r_[2])
    print(part2(1e6, res[0][1]))
