"""Own solver for waves of the slow limit (section 5 table, free ring length): unknown phi_M, zeta, P_1..P_nc on a Radau IIA mesh and d = 1/n.
Rates are those stored by the author, solution computed from own equations.   usage: slow.py STARTFILE NC K"""
import sys, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import splu
from waves import lag, CR, DM, s6
z = np.load(sys.argv[1]); nc, K = int(sys.argv[2]), int(sys.argv[3]); qq = z['q']; a, be = np.exp(qq[0]), np.exp(qq[1]); c = np.full(nc, np.exp(qq[2])/nc)
k = 1/float(z['kap']); b = a*(1-be)/(be*k); d = float(z['d'])
# author's grid: t = c + atan2(eps sin y, cos y)/pi, y = pi(s-.5)
Ng, eps, cc = int(z['N']), float(z['eps']), float(z['c']); y = np.pi*(np.arange(Ng)/Ng-.5); tg = (cc+np.arctan2(eps*np.sin(y), np.cos(y))/np.pi) % 1; o = np.argsort(tg)
u0 = lambda t: np.interp(t, tg[o], z['u'][o], period=1)
f = np.linspace(0, 1, 40001); L = u0(f); w = np.r_[0, np.cumsum(np.abs(np.diff(L))/np.ptp(L)+1.*np.diff(f))]; mesh = np.interp(np.linspace(0, 1, K+1), w/w[-1], f); H = np.diff(mesh)
ts = (mesh[:-1, None]+H[:, None]*CR).ravel(); N = 3*K; idx = np.arange(N).reshape(K, 3); full = np.c_[np.roll(idx[:, 2], 1), idx]
D = sp.csr_matrix(((DM[None]/H[:, None, None]).ravel(), (np.repeat(np.arange(N), 4), np.repeat(full, 3, axis=0).ravel())), shape=(N, N)); I = sp.identity(N, format='csr')
def S(d, der=False):
    t = (ts+d) % 1; i = np.clip(np.searchsorted(mesh, t, side='right')-1, 0, K-1); return sp.csr_matrix(((lag((t-mesh[i])/H[i], der)/(H[i][:, None] if der else 1)).ravel(), (np.repeat(np.arange(N), 4), full[i].ravel())), shape=(N, N))
wq = (H[:, None]*np.array([(16-s6)/36, (16+s6)/36, 1/9])).ravel()
# start: solve the linear cities one after the other for the given phi_M
def lin(A, s): return splu((D+sp.diags(A)).tocsc()).solve(np.full(N, s))
l = u0(ts); ph = np.exp(l); q = be+(1-be)*ph; ze = lin((a+b*ph)/q, a+b); lv = l+np.log(ze/q); P = []
for ci in c: P.append(lin(ci*np.exp(lv), ci)); lv = lv+np.log(P[-1])
U = [l, np.log(ze)]+[np.log(p) for p in P]; M = nc+2; ref = D@l; ref /= np.abs(ref).max(); dg = sp.diags
for it in range(25):
    l, lz = U[0], U[1]; ph = np.exp(l); q = be+(1-be)*ph; dq = (1-be)*ph/q          # ln p = lz - ln q
    p = np.exp(lz)/q; v = p*ph; bl = [[None]*(M+1) for _ in range(M+1)]; res = []
    eZ = np.exp(-lz); r = (a*(1-p)+b*(1-v))*eZ; res.append(D@lz-r)       # (ln zeta)' = zeta'/zeta
    bl[0][1] = D+dg((a+b)*eZ); bl[0][0] = dg((a*p*(-dq)+b*v*(1-dq))*eZ)
    lf = np.log(v); dl = [1-dq, np.ones(N)]
    for i in range(nc):
        x = U[2+i]; ef = np.exp(lf); res.append(D@x-c[i]*(np.exp(-x)-ef)); row = bl[1+i]
        for j, g in enumerate(dl): row[j] = dg(c[i]*ef*g)
        row[2+i] = D+dg(c[i]*np.exp(-x)); lf = lf+x; dl = dl+[np.ones(N)]
    Sd = S(d); res.append(l-Sd@lf); last = bl[nc+1]
    for j, g in enumerate(dl): last[j] = -(Sd@dg(g))
    last[0] = last[0]+I; last[M] = sp.csr_matrix((-(S(d, True)@lf))[:, None]); bl[M][0] = sp.csr_matrix(ref[None])
    st = splu(sp.bmat(bl, format='csc')).solve(np.concatenate(res+[[0.]])); n = np.abs(st[:-1]).max(); ff = min(1, .5/n)
    U = [u-ff*s for u, s in zip(U, st[:-1].reshape(M, N))]; d -= ff*st[-1]
    if n < 1e-10: break
h = lambda u: u-1-np.log(u); l = U[0]; ph = np.exp(l); v = np.exp(U[1])*ph/(be+(1-be)*ph)
print(f'M C^{nc} K {K}: last step {n:.0e}  k {k:.1f} (a {a:.3f}, beta {be:.5f}, c {c[0]:.4f})  n = {1/d:.2f}  phi {ph.min():.2e} .. {ph.max():.3f}  gain of M {wq@(h(v)-h(ph)):+.6f}')
