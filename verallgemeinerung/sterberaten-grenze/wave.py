"""Periodic travelling waves of the full model (rates from networks.py): pair j behaves like pair 0, delayed by j T/n.
One unit is solved: phi (pressure on M, relative to equilibrium) -> output of the last city, shifted by T/n = phi.
Trigonometric collocation in s with t = map(s) clustered at the steep front; unknowns ln phi and the period T.
Floating point, no proof.   usage: wave.py NET [N eps]"""
import os, sys
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
import numpy as np
from scipy.linalg import lu_factor, lu_solve
from networks import NETS, equilibrium
def trig(N, x):
    y = np.pi*(x[:, None] - np.arange(N)[None, :]/N); s = np.sin(y); near = np.abs(s) < 1e-13
    s = np.where(near, 1, s); return np.where(near, 1., np.sin(N*y)/(N*s))
class Grid:
    def __init__(g, N, eps, c):
        assert N % 2; g.N, g.eps, g.c = N, eps, c; s = np.arange(N)/N; y = np.pi*(s - .5)
        g.t = c + np.arctan2(eps*np.sin(y), np.cos(y))/np.pi; g.dt = eps/(np.cos(y)**2 + eps**2*np.sin(y)**2)
        k = np.fft.fftfreq(N, 1/N); D = np.real(np.fft.ifft(2j*np.pi*k[:, None]*np.fft.fft(np.eye(N), axis=0), axis=0))
        g.D = D/g.dt[:, None]; g.w = g.dt/N
    def inv(g, t):
        x = (t - g.c + .5) % 1 - .5; return .5 + np.arctan2(np.sin(np.pi*x), g.eps*np.cos(np.pi*x))/np.pi
    def at(g, t): return trig(g.N, g.inv(t))
    def tail(g, u): h = np.abs(np.fft.fft(u)); return h[g.N//2-4:g.N//2].max()/h.max()
def city(G, u, T, c, jac=True):
    """periodic response (x,y,z relative to equilibrium) to the pressure F* exp(u); d ln y/du, d ln y/dT"""
    N = G.N; I = np.eye(N); D = G.D/T; f = np.exp(u); xs, ys, zs = equilibrium(c)
    r = c['gam'] + c['muI']; e = c['dl'] + c['muR']; a = c['muS'] + c['nu']; F = c['F']
    Rb = np.linalg.solve(D + r*I, F*I)                       # y = Rb (x f)
    if c['dl']:
        lz = lu_factor(D + e*I); Zy = lu_solve(lz, c['gam']*Rb); Zx = lu_solve(lz, c['nu']*I)
        L = D + np.diag(a + F*f) - c['dl']*(Zy*f[None, :] + Zx)
    else: Zy = None; L = D + np.diag(a + F*f)
    lu = lu_factor(L); x = lu_solve(lu, np.full(N, c['birth'])); y = Rb@(x*f)
    if Zy is not None: z = Zy@(x*f) + Zx@x
    else: z = np.linalg.solve(D + e*I, c['gam']*y)
    if not jac: return x/xs, y/ys, z/zs, None, None
    X = -np.diag(F*x*f)
    if Zy is not None: X = X + c['dl']*Zy*(x*f)[None, :]
    J = Rb@(f[:, None]*lu_solve(lu, X) + np.diag(x*f))/y[:, None]
    h = 1e-6; yp = city(G, u, T*(1+h), c, False)[1]; ym = city(G, u, T*(1-h), c, False)[1]
    return x/xs, y/ys, z/zs, J, (np.log(yp) - np.log(ym))/(2*h)
def unit(G, u, T, cities, jac=True):
    J, dT, out = np.eye(G.N), np.zeros(G.N), []
    for c in cities:
        x, y, z, Jc, dc = city(G, u, T, c, jac); out.append((x, y, z)); u = np.log(y)
        if jac: J = Jc@J; dT = Jc@dT + dc
    return u, J, dT, out
def newton(G, u, T, net, tol=1e-11, it=25, verbose=False):
    """unknown ln phi and ln T"""
    N = G.N; S = G.at(G.t + 1/net['n'])
    for i in range(it):
        x, J, dT, _ = unit(G, u, T, net['unit']); r = S@x - u; du = G.D@u
        if not (np.isfinite(x).all() and np.isfinite(J).all()): return None
        A = np.zeros((N+1, N+1)); A[:N, :N] = S@J - np.eye(N); A[:N, N] = S@dT; A[N, :N] = du/np.abs(du).max()*G.w*N/10
        s = np.linalg.solve(A, np.r_[r, 0]); m = np.abs(s).max(); f = min(1, .5/m)
        if verbose: print(i, np.abs(r).max(), m, T)
        if not np.isfinite(m) or m > 1e3: return None
        u = u - f*s[:N]; T *= np.exp(-f*s[N])
        if m < tol or (m < 1e-8 and i > 6): return u, T, np.abs(r).max()
    return None
def regrid(G, u, N, eps):
    tt = np.linspace(0, 1, 8001)[:-1]; v = G.at(tt)@u; c = tt[np.argmax(np.abs(np.roll(v, -1) - np.roll(v, 1)))]
    H = Grid(N, eps, c); return H, G.at(H.t)@u
if __name__ == "__main__":
    name = sys.argv[1]; net = NETS[name]; d = np.load(f'results/start_{name}.npz')
    G = Grid(int(d['N']), float(d['eps']), float(d['c'])); u, T = d['u'], float(d['T'])
    N = int(sys.argv[2]) if len(sys.argv) > 2 else G.N; eps = float(sys.argv[3]) if len(sys.argv) > 3 else G.eps
    G, u = regrid(G, u, N, eps); r = newton(G, u, T, net)
    if r is None: sys.exit('no wave found')
    u, T, res = r; _, _, _, out = unit(G, u, T, net['unit'], False)
    print(f"{name}: n {net['n']} cities {net['n']*len(net['unit'])}  N {N} eps {eps}  T {T:.10f}  residual {res:.1e}  tail {G.tail(u):.0e}")
    for i, (x, y, z) in enumerate(out):
        h = lambda q: G.w@(q - 1 - np.log(q)); ph = np.exp(u) if i == 0 else out[i-1][1]
        print(f"  city {i}: y/y* {y.min():.4f} .. {y.max():.4f}   mean h(phi) {h(ph):.6f}   mean h(y/y*) {h(y):.6f}   gain {h(y)-h(ph):+.6f}")
    if len(sys.argv) <= 2:          # start values of all cities: pair j at time 0 = pair 0 at time -j T/n
        E_ = G.at((-np.arange(net['n'])/net['n']) % 1)
        X = np.stack([np.stack([np.exp(E_@np.log(q)) for q in o]) for o in out])      # (city in unit, x|y|z, pair), relative
        np.savez_compressed(f'results/state_{name}.npz', X=X, T=T)
