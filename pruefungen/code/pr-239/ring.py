"""All cities of the ring, original equations (relative units), start from waves.py.
ring.py NET STATE K spectrum STEPS   own Radau IIA with fixed steps over T/n. State against the start moved by one unit, and all eigenvalues mu
                                     of the derivative of 'advance T/n, move back by one unit'; growth in one round of the wave = |mu|^n
ring.py NET STATE K sides EPS        start moved by EPS (in ln) along the single growing direction, BDF over five rounds"""
import sys, numpy as np, scipy.sparse as sp, scipy.linalg as sl
from scipy.integrate import solve_ivp
from scipy.sparse.linalg import splu
from waves import solve, CR, DM
name, st, K, mode, arg = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], float(sys.argv[5])
n, cs, T, at = solve(name, st, K, False); m = len(cs); N = n*m
q0 = np.concatenate([at(-np.arange(n)/n)[[3*c+k for c in range(m)]].T.ravel() for k in range(3)])     # order: component k, unit j, city c
p = {k: np.tile([c[k] for c in cs], n) for k in cs[0]}; pr = (np.arange(N)-1) % N; i = np.arange(N)
back = np.concatenate([k*N + ((i + m) % N) for k in range(3)])            # value of unit j+1 -> unit j
def f(q):
    x, y, z = q.reshape(3, N); J = y[pr]*x
    return np.r_[p['l']-p['al']*x-p['be']*J+p['ga']*z, p['r']*(J-y), p['e1']*y+p['e2']*x-p['e']*z]
R_ = np.r_[i, i, i, i+N, i+N, i+N, i+2*N, i+2*N, i+2*N]; C_ = np.r_[i, pr+N, i+2*N, i, pr+N, i+N, i+N, i, i+2*N]
def jac(q):
    x, y, z = q.reshape(3, N); fr = y[pr]
    return sp.csc_matrix((np.r_[-p['al']-p['be']*fr, -p['be']*x, p['ga'], p['r']*fr, p['r']*x, -p['r'], p['e1'], p['e2'], -p['e']], (R_, C_)), shape=(3*N, 3*N))
A = DM[:, 1:]; a0 = DM[:, 0]; AI = sp.kron(A, sp.identity(3*N, format='csc'), format='csc')
def step(q, h, V):
    Q = np.tile(q, 3); lin = lambda Q: splu((AI - h*sp.block_diag([jac(u) for u in Q.reshape(3, -1)])).tocsc())
    for _ in range(12):
        d = lin(Q).solve(np.kron(a0, q)+AI@Q-h*np.concatenate([f(u) for u in Q.reshape(3, -1)])); Q = Q-d
        if np.abs(d).max() < 1e-11: break
    return Q[-3*N:], lin(Q).solve(-np.kron(a0[:, None], V))[-3*N:]
def shift_map(ns):
    q, V = q0.copy(), np.eye(3*N)
    for _ in range(ns): q, V = step(q, T/n/ns, V)
    return q, V[back]
if mode == 'spectrum':
    q, V = shift_map(int(arg)); mu = sl.eigvals(V); mu = mu[np.argsort(-np.abs(mu))]
    print(f'{name}: after T/n: |ln y - ln y(start) moved| max {np.abs(np.log(q[back]/q0))[N:2*N].max():.1e}, not moved {np.abs(np.log(q/q0))[N:2*N].max():.1e}')
    print('  largest |mu|^n:', np.array2string(np.abs(mu[:6])**n, precision=4), ' number > 1.01:', (np.abs(mu)**n > 1.01).sum(), ' distance of 1 to the spectrum: %.0e' % np.abs(mu-1).min())
else:
    V = shift_map(4)[1]; mu, W = sl.eig(V); k = np.argmax(np.abs(mu)); d = W[:, k].real/q0; d /= np.abs(d).max(); d *= np.sign(d[N:2*N][np.argmin(q0[N:2*N])])
    s = solve_ivp(lambda t, q: f(q), (0, 5*T), q0*np.exp(arg*d), method='BDF', jac=lambda t, q: jac(q), rtol=1e-6, atol=1e-10, t_eval=np.linspace(0, 5*T, 21))
    print(f'{name}: moved by {arg:+} along the growing direction (+: raises the lowest y)')
    for t, q in zip(s.t, s.y.T): y = q[N:2*N]; print(f'  t/T {t/T:.2f}  y/y* {y.min():.2e} .. {y.max():.3f}  mean h {np.mean(y-1-np.log(y)):.4f}')
