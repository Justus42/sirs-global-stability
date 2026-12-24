"""Own programme for the ring waves (written from the table and equations of the text). Radau IIA collocation (3 stages) on an adapted mesh,
all of x,y,z of one unit unknown, delay T/n by interpolation, Newton with sparse LU.  usage: waves.py NET STATEFILE K"""
import sys, numpy as np, scipy.sparse as sp
from fractions import Fraction as Q
from scipy.sparse.linalg import splu
R = lambda s: Q(s)
MA = dict(L='2400', mS='2400', mI='0.2', mR='0.2', g='200000', d='200000', nu='0', F='8200000')
CA = dict(L='0.001', mS='0.001', mI='0.001', mR='0.001', g='200000', d='0.000001', nu='0', F='0.85')
MB = dict(L='0.02', mS='0.02', mI='0.02', mR='2640.02', g='200000', d='3000000000', nu='30000000000', F='180000000')
CB = dict(CA, d='0')
MC = dict(L='1740', mS='1740', mI='0.29', mR='0.29', g='200000', d='200000', nu='0', F='6500000')
NET = {'A': (400, [MA, CA]), 'B': (400, [MB, CB]), 'C': (500, [MC, dict(CA, F='0.49'), dict(CA, F='0.48')])}
def coeffs(c):
    """relative equations X' = l - al X - be f X + ga Z, Y' = r (f X - Y), Z' = e1 Y + e2 X - e Z, exact equilibrium with fractions"""
    c = {k: Q(v) for k, v in c.items()}; r = c['g']+c['mI']; e = c['d']+c['mR']
    # solve the linear equilibrium system for x,y,z by Cramer (F given)
    # L = (mS+nu+F)x - d z ; y = F x/r ; z = (g y + nu x)/e
    zx = (c['g']*c['F']/r + c['nu'])/e; x = c['L']/(c['mS']+c['nu']+c['F']-c['d']*zx); y = c['F']*x/r; z = zx*x
    assert x > 0 and c['L'] == c['mS']*x + c['mI']*y + c['mR']*z       # total balance, exact
    x0 = c['L']/(c['mS']+c['nu']-c['d']*c['nu']/e)
    return dict(l=float(c['L']/x), al=float(c['mS']+c['nu']), be=float(c['F']), ga=float(c['d']*z/x), r=float(r), e1=float(c['g']*y/z), e2=float(c['nu']*x/z), e=float(e), R=x0/x)
s6 = 6**.5
CR = np.array([(4-s6)/10, (4+s6)/10, 1.])
nodes = np.r_[0, CR]
def lag(x, der=False):      # Lagrange basis on nodes at x
    out = []
    for j in range(4):
        o = np.delete(nodes, j); P = np.poly(o)/np.prod(nodes[j]-o); out.append(np.polyval(np.polyder(P) if der else P, x))
    return np.array(out).T
DM = lag(CR, True)
def solve(name, statefile, K, verbose=True):
    n, unit = NET[name]; cs = [coeffs(c) for c in unit]; m = len(cs)
    d = np.load(statefile); X = d['X']; T = float(d['T'])          # X[city, comp, j] = value of unit j at time 0 = unit 0 at time -jT/n
    tt = (-np.arange(n)/n) % 1; o = np.argsort(tt); tt = tt[o]; g = X[:, :, o]
    ev = lambda t: np.array([[np.exp(np.interp(t, np.r_[tt, 1+tt[0]], np.log(np.r_[g[i, k], g[i, k, 0]]), period=1)) for k in range(3)] for i in range(m)])
    # mesh: equidistribute 1+|d ln y|
    f = np.linspace(0, 1, 20001); ly = np.log(ev(f)[0, 1]); w = np.r_[0, np.cumsum(np.abs(np.diff(ly))/np.ptp(ly) + np.diff(f)*1.5)]; w /= w[-1]
    mesh = np.interp(np.linspace(0, 1, K+1), w, f); H = np.diff(mesh)
    ts = (mesh[:-1, None] + H[:, None]*CR).ravel(); N = 3*K       # unknown at stage times; left end of interval i = last stage of i-1
    idx = np.arange(N).reshape(K, 3); left = np.roll(idx[:, 2], 1); full = np.c_[left, idx]
    ro = np.repeat(np.arange(N), 4); co = np.repeat(full, 3, axis=0).ravel(); va = (DM[None]/H[:, None, None]).reshape(N, 4).ravel()
    D = sp.csr_matrix((va, (ro, co)), shape=(N, N))
    a = (ts + 1/n) % 1; i = np.clip(np.searchsorted(mesh, a, side='right')-1, 0, K-1); S = sp.csr_matrix((lag((a-mesh[i])/H[i]).ravel(), (np.repeat(np.arange(N), 4), full[i].ravel())), shape=(N, N))
    U = ev(ts).reshape(3*m, N); I = sp.identity(N); dg = sp.diags
    ref = D@U[1]
    for it in range(30):
        rows = []; res = []; bl = [[None]*(3*m+1) for _ in range(3*m+1)]
        for c in range(m):
            q = cs[c]; x, y, z = U[3*c:3*c+3]; pj = 3*((c-1) % m)+1; Sh = S if c == 0 else I; fr = Sh@U[pj]
            rhs = [q['l']-q['al']*x-q['be']*fr*x+q['ga']*z, q['r']*(fr*x-y), q['e1']*y+q['e2']*x-q['e']*z]
            for k in range(3):
                res.append(D@U[3*c+k]/T - rhs[k]); bl[3*c+k][3*m] = sp.csr_matrix((-D@U[3*c+k]/T**2)[:, None])
            i0 = 3*c
            bl[i0][i0] = D/T + dg(q['al']+q['be']*fr); bl[i0][i0+2] = -q['ga']*I; bl[i0+1][i0+1] = D/T + q['r']*I; bl[i0+1][i0] = -q['r']*dg(fr)
            bl[i0+2][i0+2] = D/T + q['e']*I; bl[i0+2][i0+1] = -q['e1']*I; bl[i0+2][i0] = -q['e2']*I
            bl[i0][pj] = q['be']*dg(x)@Sh; b = -q['r']*dg(x)@Sh; bl[i0+1][pj] = b if bl[i0+1][pj] is None else bl[i0+1][pj]+b
        bl[3*m][1] = sp.csr_matrix(ref[None]/np.abs(ref).max()); res = np.concatenate(res+[[0.]])
        J = sp.bmat(bl, format='csc'); sc = 1/np.maximum(np.abs(J).max(axis=1).toarray().ravel(), 1e-300); J = dg(sc)@J
        st = splu(J.tocsc()).solve(sc*res); dU = st[:-1].reshape(3*m, N); rel = np.abs(dU/U).max(); ff = min(1, .5/rel)
        U = U - ff*dU; T -= ff*st[-1]
        if verbose: print(f'   it {it} rel step {rel:.2e} T {T:.10f}', flush=True)
        if rel < 1e-10: break
    assert (U > 0).all() and rel < 1e-7
    wq = (H[:, None]*np.array([(16-s6)/36, (16+s6)/36, 1/9])).ravel(); h = lambda u: u-1-np.log(u)
    print(f"{name} K {K}: T = {T:.10f}  R0 = {np.prod([float(q['R']) for q in cs])**(1/m):.4f}")
    for c in range(m):
        y = U[3*c+1]; f = U[3*((c-1) % m)+1]; print(f'   city {c}: y/y* {y.min():.4f} .. {y.max():.4f}  mean h(y)-h(phi) = {wq@(h(y)-h(f)):+.6f}')
    def at(t):    # wave of unit 0 at times t (in units of T)
        t = np.asarray(t) % 1; i = np.clip(np.searchsorted(mesh, t, side='right')-1, 0, K-1); L = lag((t-mesh[i])/H[i]); return np.einsum('ij,cij->ci', L, U[:, full[i]])
    return n, cs, T, at
if __name__ == '__main__':
    solve(sys.argv[1], sys.argv[2], int(sys.argv[3]))
