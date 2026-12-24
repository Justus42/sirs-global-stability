"""The wave found by beispiel.py put into the RAW equations of SATZ.md section 2 (x, a, y, z in all 600 cities, no rescaling), forward in time
with BDF instead of Radau, over 1, 3 and 10 steps T; control: comparison without moving by a pair. usage: roh.py net.json"""
import json, sys, numpy as np, scipy.sparse as sp
from scipy.integrate import solve_ivp
from ring import Ring
N = json.load(open(sys.argv[1])); n = N['pairs']; R = Ring(N['M'], N['C'], N['WMC'], N['WCM'], n); w = np.load('wave600.npz'); T = float(w['T']); q = w['u'].reshape(6, n)
aM, yM, zM = R.a*q[1], R.y*q[2], R.z*q[3]; xM = R.S*q[0]-aM-yM-zM; xC, aC = R.xC*q[4], R.aC*q[5]; roC = N['C']['ga']+N['C']['mu']
# y and z of C do not act on anything; y in balance, z at the size without infection
X0 = np.stack([np.r_[xM, xC], np.r_[aM, aC], np.r_[yM, N['C']['al']*aC/roC], np.r_[zM, 1-xC]])
p = {k: np.r_[np.full(n, N['M'][k]), np.full(n, N['C'][k])] for k in N['M']}; i = np.arange(n); m = 2*n
W = sp.csr_matrix((np.r_[np.full(n, N['WMC']), np.full(n, N['WCM'])], (np.r_[i, n+i], np.r_[n+(i-1) % n, i])), shape=(m, m)); D = sp.diags
def f(t, u):
    x, a, y, z = u.reshape(4, m); J = x*(W@a)
    return np.concatenate([p['mu']-(p['mu']+p['nu'])*x+p['de']*z-J, J-(p['al']+p['ka']+p['mu']+p['da'])*a, p['al']*a-(p['ga']+p['mu']+p['dy'])*y, p['ka']*a+p['ga']*y+p['nu']*x-(p['de']+p['mu']+p['eta'])*z])
def jac(t, u):
    x, a, y, z = u.reshape(4, m); F = W@a; Z = D(x)@W
    return sp.bmat([[D(-(p['mu']+p['nu'])-F), -Z, None, D(p['de'])], [D(F), Z-D(p['al']+p['ka']+p['mu']+p['da']), None, None], [None, D(p['al']), D(-(p['ga']+p['mu']+p['dy'])), None], [D(p['nu']), D(p['ka']), D(p['ga']), D(-(p['de']+p['mu']+p['eta']))]], format='csc')
s = solve_ivp(f, (0, 10*T), X0.ravel(), method='BDF', jac=jac, rtol=1e-8, atol=np.maximum(X0.ravel(), 1e-30)*1e-10, t_eval=np.arange(11)*T); print(s.message)
for k in (1, 3, 10):
    U = s.y[:, k].reshape(4, m); d = lambda j: max(np.abs(U[v][:n]/np.roll(X0[v][:n], j)-1).max() for v in range(4)); e = max(np.abs(U[v][n:]/np.roll(X0[v][n:], k)-1).max() for v in (0, 1))
    print('after %2d T: M %.1e, C (x, a) %.1e; control, not moved: %.2f; infected in M max/min %.1f; smallest number %.1e' % (k, d(k), e, d(0), U[1][:n].max()/U[1][:n].min(), U.min()))
