"""Second, independently written verification of Satz W (wave of the limit model) with ball/interval arithmetic.
Coefficients, residual, symbols and the final inequalities: Arb balls (python-flint). The product I - A*DF: kernel.cpp, directed rounding.
Only the starting guess comes from the pull request, it is refined here and its origin does not matter for the proof.
(results/xbar.npz is the refined approximation of the run K = 800, Ks = 700)
usage: wave_interval.py guess.npz K Ks workdir [shift of lambda | c=NUM/DEN | sabotage]"""
import os
import subprocess
import sys
import time

import numpy as np
from flint import acb, acb_poly, arb, ctx, fmpq

ctx.prec = 200
T0 = time.time()
N, M = 200, fmpq(399, 10)
Cc = fmpq(5694, 10000)
guess, K, Ks, wd = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
extra = sys.argv[5] if len(sys.argv) > 5 else ''
if extra.startswith('c='):
    Cc = fmpq(*map(int, extra[2:].split('/')))
lshift = float(extra) if extra and extra != 'sabotage' and not extra.startswith('c=') else 0.
os.makedirs(wd, exist_ok=True)
D, dim = 2*K+1, 3*(2*K+1)+1
TWOPI = 2*arb.pi()
PH = [acb(0, TWOPI*k/N).exp() for k in range(N)]


class Tr:
    """trigonometric polynomial sum_{|k|<=H} c_k e^{2 pi i k t}, c_k balls; coefficient k sits at index k+H"""
    def __init__(self, p, H): self.p, self.H = p, H
    def __mul__(self, o):
        if isinstance(o, Tr): return Tr(self.p*o.p, self.H+o.H)
        return Tr(self.p*acb_poly([acb(o)]), self.H)
    def lift(self, H): return self.p*acb_poly([0]*(H-self.H)+[1])
    def __add__(self, o): H = max(self.H, o.H); return Tr(self.lift(H)+o.lift(H), H)
    def __sub__(self, o): return self+o*(-1)
    def c(self): x = [self.p[i] for i in range(2*self.H+1)]; return x
    def shift(self): return Tr(acb_poly([z*PH[(i-self.H) % N] for i, z in enumerate(self.c())]), self.H)
    def ddt(self): return Tr(acb_poly([z*acb(0, TWOPI*(i-self.H)) for i, z in enumerate(self.c())]), self.H)
    def norm(self): return sum((abs(z) for z in self.c()), arb(0))


ONE = Tr(acb_poly([1]), 0)


def tr(z): return Tr(acb_poly([acb(float(x.real), float(x.imag)) for x in z]), (len(z)-1)//2)      # doubles, exact


def nonlin(a, v, P):
    """(3) is a' = lam*N1, v' = lam*N2, P' = lam*N3"""
    Q = (P*a).shift()
    return a*(Q-a)*M, (ONE-Q*v)*M, P*(v-P)*Cc, Q


def F(l, a, v, P):
    n1, n2, n3, _ = nonlin(a, v, P)
    return a.ddt()-n1*l, v.ddt()-n2*l, P.ddt()-n3*l


def symbols(l, a, v, P):
    Q, sa, sP = (P*a).shift(), a.shift(), P.shift()
    lm, lc = l*M, l*Cc
    return [(a*2-Q)*lm, a*sP*(-lm), a*sa*(-lm), v*sP*lm, Q*lm, v*sa*lm, P*(-lc), (P*2-v)*lc]


def up(x):
    """double >= x for a real ball x"""
    f = float(x.upper().mid()) if not x.is_exact() else float(x)
    while not (arb(f) >= x): f = np.nextafter(f, np.inf)
    return f


def box(z): return [up(-z.real), up(z.real), up(-z.imag), up(z.imag)]


def boxes(t, H): off = H-t.H; out = np.zeros((2*H+1, 4)); out[off:off+2*t.H+1] = [box(z) for z in t.c()]; return out


def mid(t, L):
    z = np.array([complex(float(x.real.mid()), float(x.imag.mid())) for x in t.c()]); H = t.H
    return z[H-L:H+L+1] if H >= L else np.pad(z, L-H)


def floatDF(l, a, v, P, g):
    """plain floating point matrix, only used to find the approximate inverse"""
    sy = [mid(s, 2*Ks) for s in symbols(l, a, v, P)]
    k = np.arange(-K, K+1); j = k[:, None]-k[None, :]+2*Ks; ok = (j >= 0) & (j < 4*Ks+1); j = np.clip(j, 0, 4*Ks); ph = np.exp(2j*np.pi*k/N)
    W = np.zeros((dim, dim), complex)
    for s, (r, c, sh) in zip(sy, ((0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 0, 1), (1, 1, 0), (1, 2, 1), (2, 1, 0), (2, 2, 0))):
        W[1+r*D:1+(r+1)*D, 1+c*D:1+(c+1)*D] += np.where(ok, s[j], 0)*(ph if sh else 1)
    i = np.arange(3*D); W[1+i, 1+i] += np.tile(2j*np.pi*k, 3)
    for b, x in enumerate(nonlin(a, v, P)[:3]): W[1+b*D:1+(b+1)*D, 0] = -mid(x, K)
    W[0, 1:1+D] = g
    return W


def sym(z): return (z+np.conj(z[::-1]))/2


d = np.load(guess)
lam = 1.0000467
x = []
for q in 'avP':
    z = d[q]; H = len(z)//2
    x.append(sym(z[H-Ks:H+Ks+1] if H >= Ks else np.pad(z, Ks-H)))
g = np.zeros(D, complex); g[K-Ks:K+Ks+1] = np.conj(2j*np.pi*np.arange(-Ks, Ks+1)*x[0])      # phase condition, fixed doubles with g[-k] = conj g[k]
g[K] = 0
A = None
for it in range(6):
    a, v, P = map(tr, x)
    if it in (0, 2): A = np.linalg.inv(floatDF(arb(lam), a, v, P, g))
    r = np.r_[0, np.concatenate([mid(f, K) for f in F(arb(lam), a, v, P)])]
    s = A@r; lam -= s[0].real; x = [sym(z-s[1+b*D:1+(b+1)*D][K-Ks:K+Ks+1]) for b, z in enumerate(x)]
    print('newton step %.2e' % np.abs(s).sum(), flush=True)
lam += lshift
a, v, P = map(tr, x)
l = arb(lam)
A = np.linalg.inv(floatDF(l, a, v, P, g))
np.savez(wd+'/xbar.npz', a=x[0], v=x[1], P=x[2], lam=lam, g=g)
# --- rigorous data for the kernel
HB = 2*Ks
sy = symbols(l, a, v, P)
if extra == 'sabotage': sy[3] = sy[3]*(-1)             # wrong sign on purpose, test_kernel.py must notice
nl = nonlin(a, v, P)[:3]
f = F(l, a, v, P)
HL = max(t.H for t in f)
assert HL == 3*Ks
np.array([[z.real, z.imag] for z in A.ravel()]).tofile(wd+'/A.bin')
# the lambda column has band 3*Ks, everything is padded to one common H
np.concatenate([boxes(s, HL) for s in sy]).tofile(wd+'/sym.bin')
np.concatenate([boxes(t*(-1), HL) for t in nl]).tofile(wd+'/lamcol.bin')
rb = [boxes(t, HL) for t in f]
np.concatenate([np.zeros((1, 4))]+[t[HL-K:HL+K+1] if HL >= K else np.pad(t, ((K-HL, K-HL), (0, 0))) for t in rb]).tofile(wd+'/res.bin')
np.array([[-z.real, z.real, -z.imag, z.imag] for z in g]).tofile(wd+'/eta.bin')
np.array([box(z) for z in PH]).tofile(wd+'/ph.bin')
np.array([up(-TWOPI), up(TWOPI)]).tofile(wd+'/twopi.bin')
open(wd+'/meta.txt', 'w').write('%d %d %d' % (K, HL, N))
print('data %.0fs' % (time.time()-T0), flush=True)
here = os.path.dirname(os.path.abspath(__file__))
subprocess.check_call([here+'/kernel', wd])
print('kernel %.0fs' % (time.time()-T0), flush=True)
RA = np.fromfile(wd+'/RA.bin').reshape(4, dim)
RB = np.fromfile(wd+'/RB.bin').reshape(4, dim+1)
RT = np.fromfile(wd+'/RT.bin').reshape(4, 3, 2*HL)
# --- final inequalities in ball arithmetic (all inputs are upper bounds)
iK = 1/(TWOPI*(K+1))
ny = [t.norm() for t in sy]
place = ((0, 0), (0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2))
Ytail = [sum((abs(z)/(TWOPI*abs(i-t.H)) for i, z in enumerate(t.c()) if abs(i-t.H) > K), arb(0)) for t in f]
hat = [abs(l), a.norm(), v.norm(), P.norm()]


def colmax(w, R, wc):
    """upper bound of max over columns of sum_b w_b R_bj / wc_j"""
    s = np.array(w)@R/wc
    idx = np.argsort(-s)[:20]                     # floats select the largest columns, their relative error (< 1e-13) is covered by the margin 2^-30
    best = max((up(sum((arb(w[b])*arb(float(R[b, j])) for b in range(4)), arb(0))/arb(float(wc[j]))) for j in idx))
    return arb(best)*(1+arb(2)**(-30))


def bounds(w):
    W = [arb(t) for t in w]
    Y = sum((W[b]*arb(float(RB[b, dim])) for b in range(4)), arb(0))+sum((W[1+b]*Ytail[b] for b in range(3)), arb(0))
    wc = np.r_[w[0], np.repeat(w[1:], D)]
    parts = [colmax(w, RB[:, :1], wc[:1])]
    parts += [colmax(w, RB[:, 1+b*D:1+(b+1)*D], wc[1+b*D:1+(b+1)*D]) for b in range(3)]
    parts += [colmax(w, RT[:, b], np.full(2*HL, w[1+b])) for b in range(3)]
    far = [[arb(0)]*3 for _ in range(3)]
    for s, (r, c) in zip(ny, place): far[r][c] = far[r][c]+s*iK
    parts += [sum((W[1+r]*far[r][c] for r in range(3)), arb(0))/W[1+c] for c in range(3)]
    al = [arb(max(up(colmax(w, RA[:, 1+b*D:1+(b+1)*D], np.ones(D))), up(W[1+b]*iK))) for b in range(3)]
    return Y, parts, al


def G(al, w, r):
    """bound of |A (DF(X+h) - DF(X))| for |h| <= r: second differences of the monomials with all signs +"""
    W = [arb(t) for t in w]
    def dN(q):
        l_, a_, v_, p_ = q
        return [[M*(a_*a_*p_+a_*a_), l_*M*(2*a_*p_+2*a_), arb(0), l_*M*a_*a_],
                [M*(1+p_*a_*v_), l_*M*p_*v_, l_*M*p_*a_, l_*M*a_*v_],
                [Cc*(p_*v_+p_*p_), arb(0), l_*Cc*p_, l_*Cc*(v_+2*p_)]]
    X, Z = dN([h+arb(r)/t for h, t in zip(hat, W)]), dN(hat)
    return max(up(sum((al[b]*(X[b][c]-Z[b][c]) for b in range(3)), arb(0))/W[c]) for c in range(4))


res = None
best = None
for w0 in (1., 10., 100.):
    for wv in (.1, .2, .3, .5, 1.):
        for wP in (3., 6., 10., 16., 30.):
            w = np.array([w0, 1., wv, wP]); wc = np.r_[w[0], np.repeat(w[1:], D)]
            z = max((w@RB[:, :dim]/wc).max(), max((w@RT[:, b]/w[1+b]).max() for b in range(3)))
            if best is None or z < best[0]: best = (z, w)
w = best[1]
for w in (best[1], np.array([1., 1., .3, 10.])):
    Y, parts, al = bounds(w)
    Z1 = arb(max(up(p) for p in parts))
    print('K', K, 'Ks', Ks, 'weights', list(map(float, w)), 'Y <= %.3e' % up(Y), 'Z1 <= %.4f' % up(Z1))
    print('  column maxima: lambda %.3f | a v P, |k|<=K: %.3f %.3f %.3f | K<|k|<=K+band: %.3f %.3f %.3f | beyond: %.3f %.3f %.3f' % tuple(up(p) for p in parts))
    done = False
    for e in range(-140, -30):
        r = 10.0**(e/10)
        q = Z1+arb(G(al, w, r))
        if q < 1 and Y+q*arb(r) < arb(r):
            print('  PROVED: exactly one zero within %.3e, contraction <= %.4f' % (r, up(q)))
            big = [t for t in 10.0**np.arange(-10, -2, .1) if Z1+arb(G(al, w, t)) < 1 and Y+(Z1+arb(G(al, w, t)))*arb(t) < arb(t)]
            print('  unique in the ball of radius %.2e' % max(big) if big else '')
            done = True
            if res is None: res = (w, Y, Z1, al)
            break
    if not done: print('  NO RADIUS WORKS')
ev = lambda t: sum((z for z in t.c()), acb(0)).real
print('lambda = %.15f, a(0) = %s, v(0) = %s, P(0) = %s, |a_1| = %s, eta(abar) = %s' % (lam, *[t.str(10) for t in (ev(a), ev(v), ev(P), abs(a.c()[a.H+1]))],
      sum((acb(complex(z))*c for z, c in zip(g[K-Ks:K+Ks+1], a.c())), acb(0)).str(3)))
print('norms of a, v, P: %s, time %.0fs' % (', '.join(h.str(6) for h in hat[1:]), time.time()-T0))
if res and not extra:
    import section5
    w, Y, Z1, al = res
    section5.run(l, (a, v, P), (P*a).shift(), RA, w, Y, lambda r: Z1+arb(G(al, w, r)), K)
