"""PR 23, check of the whole chain of inequalities on simulated networks (own integrator setup, own quantities).

Variables: Y=ln y, z, plus running integrals. For every run and window the following exact consequences are tested:
 (P)  z_i(t) <= exp(-delta t) + C_i y_i(t)^theta_i                                   (section 3, item 2)
 (M)  min_i y_i/v_i does not fall while it is below its threshold                     (section 3, item 3)
 (1)  slack1 = gamma + [ln y]/T - G (W g)/g >= 0
 (2)  G<z/x> - <z> = (gamma/kappa) (<H> + (1-G)[Phi]/(kappa T)),  <H> >= 0
 (C)  final distance to the endemic equilibrium, which is computed separately from several starts (uniqueness).
"""
import signal, sys, time
import numpy as np
from multiprocessing import Pool
from scipy.integrate import solve_ivp

def equilibrium(W, g, d, rng):
    """monotone iteration: y -> f/(g + f(1+g/d)), f = W y, from above and from random starts"""
    out = []
    for k in range(4):
        y = np.ones(len(g)) if k == 0 else 10**rng.uniform(-6, 0, len(g))
        for _ in range(200000):
            f = W@y; y2 = f/(g+f*(1+g/d))
            if np.max(np.abs(y2/y-1)) < 1e-15: break
            y = y2
        out.append(y)
    return out[0], max(np.max(np.abs(o/out[0]-1)) for o in out)

def abscissa(W, g, d, y):
    n = len(g); f = W@y; x = 1-(1+g/d)*y
    J = np.block([[x[:, None]*W-np.diag(g+f), -np.diag(f)], [np.diag(g), -np.diag(d)]])
    return np.linalg.eigvals(J).real.max()

def run(seed):
    rng = np.random.default_rng(seed)
    n = int(rng.integers(1, 7)); kind = seed % 4
    if n == 1: W = np.array([[1.]])
    elif kind == 0:                                            # directed cycle, W_ii = 0
        W = np.zeros((n, n)); W[np.arange(n), (np.arange(n)+1) % n] = 10**rng.uniform(-1, 1, n)
    else:
        W = 10**rng.uniform(-2, 1, (n, n))*(rng.random((n, n)) < .5)
        W[np.arange(n), (np.arange(n)+1) % n] += 10**rng.uniform(-2, 0, n)
        if kind == 1: np.fill_diagonal(W, 0)
    g = 10**rng.uniform(-1, 1, n); d = 10**rng.uniform(-1.7, 1, n)
    A = W/g[:, None]; ev, V = np.linalg.eig(A); i = ev.real.argmax()
    R0 = 10**rng.uniform(.03, 1.3); W = W*R0/ev[i].real; v = np.abs(V[:, i].real)
    k = g+d; th = d/k; C = g*k/d**2
    ye, uniq = equilibrium(W, g, d, rng); ze = g*ye/d
    lam = abscissa(W, g, d, ye)
    # start: one infected city, some cities completely immune, or everything random
    y0 = np.zeros(n); z0 = np.zeros(n)
    if rng.random() < .6:
        j = rng.integers(n); y0[j] = 10**rng.uniform(-6, -1); z0[:] = rng.random(n)*(1-y0)
        im = rng.random(n) < .5; im[j] = False; z0[im] = 1
        z0[j] = 1-y0[j] if rng.random() < .5 else z0[j]
    else:
        p = rng.dirichlet([.5]*3, n); y0, z0 = p[:, 0], p[:, 1]
    fn = lambda t, u: np.concatenate([(1-u[:n]-u[n:])*(W@u[:n])-g*u[:n], g*u[:n]-d*u[n:]])
    ts = 1e-2/max(g.max(), W.sum(1).max(), d.max())
    # positivity after a short time (steps are tiny; a city m links away has y ~ t^m)
    s = solve_ivp(fn, (0, 50*ts), np.concatenate([y0, z0]), method='DOP853', rtol=1e-11, atol=1e-30)
    u = s.y[:, -1]
    if u[:n].min() <= 0: return seed, None
    t1 = 50*ts
    def fl(t, q):
        Y, z = q[:n], q[n:2*n]; y = np.exp(Y); x = 1-y-z; w = 1-k/g*z; Wy = W@y
        return np.concatenate([x*Wy/y-g, g*y-d*z, np.log(x), Y, y, z, z/x, w*(x-w)/(1-w), (x-w)/(1-w)])
    Tend = t1 + min(max(40/abs(lam), 60/min(g.min(), d.min())), 2e4)
    q0 = np.concatenate([np.log(u[:n]), u[n:], np.zeros(7*n)])
    grid = np.unique(np.concatenate([np.geomspace(t1, Tend, 200), np.linspace(t1, Tend, 400)]))
    grid[0], grid[-1] = t1, Tend
    s = solve_ivp(fl, (t1, Tend), q0, method='LSODA', rtol=1e-9, atol=1e-11, t_eval=grid)
    if not s.success: return seed, None
    Y = s.y[:n]; z = s.y[n:2*n]; y = np.exp(Y); x = 1-y-z; I = s.y[2*n:].reshape(7, n, -1)
    P = (z - np.exp(-np.outer(d, s.t)) - C[:, None]*np.exp(th[:, None]*Y)).max()
    M = (y/v[:, None]); am = M.argmin(0); Mm = M.min(0)
    xmin = x[am, np.arange(len(am))]                           # x in the city that attains the minimum
    fall = 0.
    both = (xmin[:-1] > 1/R0*(1+1e-6)) & (xmin[1:] > 1/R0*(1+1e-6)) & (am[:-1] == am[1:])
    if both.any(): fall = (np.log(Mm[:-1])-np.log(Mm[1:]))[both].max()
    # pointwise form, exact at every instant: in the minimising city y'/y >= gamma (R0 x - 1)
    j = np.arange(len(am)); rate = xmin*(W@y)[am, j]/y[am, j]-g[am]
    point = ((rate-g[am]*(R0*xmin-1))/(g[am]*R0)).min()
    jumps = int((am[:-1] != am[1:]).sum())
    s1 = []; hs = []; idn = []
    m = len(s.t)
    for a, b in [(0, m-1), (0, m//3), (m//4, m//2), (0, m//8), (m//2, m-1), (m//10, m//5)]:
        T = s.t[b]-s.t[a]; A = (I[:, :, b]-I[:, :, a])/T
        G = np.exp(A[0]); gg = np.exp(A[1]); mm = A[2]; zz = A[3]; zx = A[4]
        s1.append(((g+(Y[:, b]-Y[:, a])/T-G*(W@gg)/gg)/g).min())
        w = 1-(k/g)[:, None]*z; Phi = lambda c: -w[:, c]-(1-G)*np.log(1-w[:, c])
        H = k/g*(G*zx-zz)-(1-G)*(A[5]-G*A[6])                  # <H> from its definition, log term is zero
        hs.append(H.min())
        idn.append(np.abs(G*zx-zz-g/k*(H+(1-G)*(Phi(b)-Phi(a))/(k*T))).max())
    dist = max(np.abs(y[:, -1]-ye).max(), np.abs(z[:, -1]-ze).max())
    expo = -lam*(Tend-t1)
    return seed, (n, P, fall, jumps, min(s1), min(hs), max(idn), dist, expo, uniq, lam, y.min(), x.min(), point)

def guarded(seed, limit=15):
    """a run that needs more than `limit` seconds is given up and reported, not silently dropped"""
    def stop(*a): raise TimeoutError
    signal.signal(signal.SIGALRM, stop); signal.alarm(limit)
    try: return run(seed)
    except TimeoutError: return seed, None
    finally: signal.alarm(0)

if __name__ == '__main__':
    t0 = time.time(); N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    with Pool(4) as p: res = p.map(guarded, range(N), chunksize=4)
    bad = [s for s, r in res if r is None]; R = np.array([r for s, r in res if r is not None]); S = [s for s, r in res if r is not None]
    names = ['n', 'P', 'fall', 'jumps', 'slack1', 'H', 'ident', 'dist', 'expo', 'uniq', 'lam', 'ymin', 'xmin', 'point']
    c = {a: R[:, i] for i, a in enumerate(names)}
    print(f"{len(R)} runs, {len(bad)} not integrated {bad[:10]}, {time.time()-t0:.0f} s")
    print(f"(P) worst z - bound: {c['P'].max():.2e}")
    print(f"(M) largest fall of ln M between grid points with x>1/R0 in the minimising city: {c['fall'].max():.2e}; runs in which the minimum changes city: {(c['jumps']>0).sum()}")
    print(f"    pointwise, y'/y - gamma (R0 x - 1) in the minimising city, relative: >= {c['point'].min():.1e}")
    top = np.argsort(-c['fall'])[:5]; print("    seeds with the largest fall:", [(S[i], float(f"{c['fall'][i]:.1e}")) for i in top])
    print(f"(1) smallest slack: {c['slack1'].min():.2e}")
    print(f"(2) smallest <H>: {c['H'].min():.2e}; largest defect of the identity: {c['ident'].max():.2e}")
    print(f"smallest y seen {c['ymin'].min():.1e}, smallest x {c['xmin'].min():.1e}")
    done = c['expo'] > 20
    print(f"(C) {done.sum()} runs longer than 20 linear relaxation times: largest final distance {c['dist'][done].max():.1e}; other {(~done).sum()} runs: {c['dist'][~done].max() if (~done).any() else 0:.1e}")
    print(f"equilibria from different starts agree to {c['uniq'].max():.1e}; largest spectral abscissa {c['lam'].max():.2e}")
