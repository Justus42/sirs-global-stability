"""Independent check of wave.py: the original equations of all cities, forward in time, no assumption about waves (BDF, sparse).
usage: simulate.py NET periods [rtol] [control|noise=0.01]
After time m T/n the state must equal the start, moved by m pairs. 'control': the same start, but in the cities M all death rates are
equal to the lowest one (then the theorem applies and the wave has to die out)."""
import sys, time, warnings
import numpy as np, scipy.sparse as sp
from scipy.integrate import solve_ivp
from networks import NETS, equilibrium
warnings.filterwarnings("ignore")
name, per, rtol = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]) if len(sys.argv) > 3 else 1e-7
opt = sys.argv[4] if len(sys.argv) > 4 else ''
net = NETS[name]; n, unit = net['n'], [dict(c) for c in net['unit']]; m = len(unit); d = np.load(f'results/state_{name}.npz'); T = float(d['T'])
if opt == 'control':
    lo = min(unit[0][k] for k in ('muS', 'muI', 'muR')); unit[0].update(birth=lo, muS=lo, muI=lo, muR=lo)
eq = np.array([equilibrium(c) for c in unit]); K = n*m      # city index i = j*m + k, predecessor i-1
get = lambda key: np.tile([c[key] for c in unit], n)
bi, mS, mI, mR, nu, ga, dl, Fs = (get(k) for k in ('birth', 'muS', 'muI', 'muR', 'nu', 'gam', 'dl', 'F')); xs, ys, zs = (np.tile(eq[:, k], n) for k in range(3))
pr = (np.arange(K) - 1) % K; W = Fs/ys[pr]
def f(t, q):
    x, y, z = q[:K]*xs, q[K:2*K]*ys, q[2*K:]*zs; J = x*W*y[pr]
    return np.r_[(bi - (mS+nu)*x - J + dl*z)/xs, (J - (ga+mI)*y)/ys, (ga*y + nu*x - (dl+mR)*z)/zs]
i = np.arange(K)
def jac(t, q):
    x, y = q[:K]*xs, q[K:2*K]*ys; F = W*y[pr]
    r = np.r_[i, i, i, i+K, i+K, i+K, i+2*K, i+2*K, i+2*K]; c = np.r_[i, pr+K, i+2*K, i, pr+K, i+K, i+K, i, i+2*K]
    v = np.r_[-(mS+nu) - F, -x*W*ys[pr]/xs, dl*zs/xs, F*xs/ys, x*W*ys[pr]/ys, -(ga+mI), ga*ys/zs, nu*xs/zs, -(dl+mR)]
    return sp.csc_matrix((v, (r, c)), shape=(3*K, 3*K))
X = d['X']; q0 = np.concatenate([X[:, k, :].T.ravel() for k in range(3)])
if opt.startswith('noise='): q0 = q0*np.exp(float(opt[6:])*np.random.default_rng(1).normal(size=3*K))
marks = sorted({s for s in [1, 10, n//4, n//2, n, 2*n, 3*n, 4*n, 6*n, 8*n, 10*n] if s <= per*n + 1e-9}); t0 = time.time()
sol = solve_ivp(f, (0, marks[-1]*T/n), q0, method='BDF', jac=jac, rtol=rtol, atol=rtol*1e-3, t_eval=np.array(marks)*T/n)
print(f"{name} {opt} cities {K} rtol {rtol:g} steps {sol.nfev} rhs calls, {sol.message}")
Y0 = np.log(q0[K:2*K]).reshape(n, m)
print('  t/T        max |ln y(t) - ln y(0) moved|   the same, not moved   largest/smallest y/y* in cities M')
for s, q in zip(marks, sol.y.T):
    Y = np.log(q[K:2*K]).reshape(n, m)
    print(f"  {s/n:8.4f}   {np.abs(Y - np.roll(Y0, s, axis=0)).max():.2e}                      {np.abs(Y - Y0).max():.2e}              {np.exp(np.ptp(Y[:, 0])):.2f}", flush=True)
print(f"  {time.time()-t0:.0f} s", file=sys.stderr)
