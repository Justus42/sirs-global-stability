"""Written after the author's files were opened: numbers quoted in the text.
Exact: sharper invasion bounds. Floating point: characteristic equation and stability criterion
of HERLEITUNGEN.md on random equilibria, own simulation (DOP853, logarithms of all 4n variables)."""
import numpy as np
from fractions import Fraction as F
from scipy.integrate import solve_ivp
from exact import EX, fr, mv, single
from floats import ev

def bound(A, B):
    lo, hi = single(A); n = len(A); C = [[(1-hi[i])*B[i][j] for j in range(n)] for i in range(n)]
    z = np.ones(n); c = np.array(C, float)
    for _ in range(20000): z = c@z+z; z /= z.max()
    z = [F(round(a*10**12), 10**12) for a in z]
    return float(min(a/b for a, b in zip(mv(C, z), z)))

for k in 'DC':
    W, M = fr(EX[k]['W']), fr(EX[k]['M'])
    print(k, 'exact lower bounds, variant 1 into E2:', bound(M, W), ' variant 2 into E1:', bound(W, M))
    print('   R0:', [max(abs(np.linalg.eigvals(np.array(A, float)))) for A in (W, M)])

# two cities, random equilibria, gamma=1: characteristic equation and stability criterion
rng = np.random.default_rng(206); bad = 0; worst = 0; N = 2000; stab = 0
for _ in range(N):
    x = rng.uniform(.05, .95, 2); t = rng.uniform(.05, .95, 2); T = 10**rng.uniform(0, 3); d = 1/T
    A = 10**rng.uniform(-1.5, 1.5, (2, 2)); B = 10**rng.uniform(-1.5, 1.5, (2, 2))
    for mode, s in (('sis', 1.), ('sirs', 1+T)):
        u, v = (1-x)*t/s, (1-x)*(1-t)/s
        W = A*(u/(x*(A@u)))[:, None]; M = B*(v/(x*(B@v)))[:, None]
        al = x*np.array([W[0, 1]*u[1]/u[0], W[1, 0]*u[0]/u[1]]); be = x*np.array([M[0, 1]*v[1]/v[0], M[1, 0]*v[0]/v[1]])
        a, b = u/x, v/x
        Z = np.zeros((2, 2)); D = np.diag; I = np.eye(2)
        if mode == 'sis': J = np.block([[D(x)@W-I-D(a), -D(a)], [-D(b), D(x)@M-I-D(b)]])
        else: J = np.block([[D(x)@W-I-D(a), -D(a), -D(a)], [-D(b), D(x)@M-I-D(b), -D(b)], [I, I, -d*I]])
        w = np.linalg.eigvals(J)
        if mode == 'sis':
            crit = (a[0]*b[1]-a[1]*b[0])*(al[1]*be[0]-al[0]*be[1]) > 0; stab += crit
            bad += crit != (w.real.max() < 0)
        for m in w:
            h = 1 if mode == 'sis' else 1+1/(m+d)
            r = sum(h*(a[i]*al[i]/(m+al.sum())+b[i]*be[i]/(m+be.sum()))/(m+h*(a[i]+b[i])) for i in (0, 1))
            worst = max(worst, abs(r-1))
print('criterion violated in', bad, 'of', N, '(stable:', stab, ') ; characteristic equation, largest error', worst)

def sim(k, start, tend, tol=1e-11):
    _, W, M, x, u, v, T = ev(k); n = len(u)
    def f(t, y):
        u, v, p, q = np.exp(y).reshape(4, n); s = 1-u-v-p-q
        return np.r_[s*(W@u)/u-1, s*(M@v)/v-1, u/p-1/T, v/q-1/T]
    te = np.linspace(.8*tend, tend, 60001)
    r = solve_ivp(f, (0, tend), np.log(start(n)), method='DOP853', rtol=tol, atol=tol, t_eval=te)
    Y = np.exp(r.y[:2*n]); h = r.y[0]-r.y[0].mean(); i = np.where((h[1:] > 0) & (h[:-1] <= 0))[0]
    c = te[i]-h[i]*(te[1]-te[0])/(h[i+1]-h[i])
    print(k, 'success', r.success, 'period', np.diff(c)[-2:], '\n  min', Y.min(1), '\n  max', Y.max(1), flush=True)
g = np.random.default_rng(1)
def rand(n): s = g.dirichlet(np.ones(4*n))/2; return s
def rare(n): return np.r_[np.full(n, 1e-2), np.full(n, 1e-9), np.full(n, .3), np.full(n, 1e-6)]   # variant 2 almost absent
def rare1(n): return np.r_[np.full(n, 1e-9), np.full(n, 1e-2), np.full(n, 1e-6), np.full(n, .3)]
for s in (rand, rand, rare, rare1): sim('D', s, 20000)
for s in (rand, rare): sim('C', s, 150000)
