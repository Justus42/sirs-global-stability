"""Control: raise muI and muR of city M by a common factor f (gamma, delta, muS and the weights stay) and follow the wave.
Condition (Z) in its simple form is muS <= 2 muI, muS <= 2 muR. If the wave survived until there, something would be wrong,
because (Z) in every city excludes any wave (DOPPELT.md). The branch is followed by arc length, so it can turn around.
usage: control.py rates-file in.npz n [N rho]"""
import os
import sys
import mpmath as mp
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block  # noqa: E402
import export  # noqa: E402
import wave as wv  # noqa: E402

R0 = [x.split() for x in open(sys.argv[1]) if x[0] != '#']
d, n = np.load(sys.argv[2]), int(sys.argv[3])
G0 = wv.Grid(len(d['l']), float(d['w']), float(d['rho']))
G = wv.Grid(int(sys.argv[4]), .5, float(sys.argv[5])) if len(sys.argv) > 4 else G0
l = G0.ev(G.t)@d['l']


def par(t):
    R = [list(r) for r in R0]
    for i in (2, 4):
        R[0][i] = mp.nstr(mp.mpf(R[0][i])*mp.exp(t), 30)
    eq, _ = export.equilibrium(R)
    return export.params(eq), R


W = np.r_[1/np.sqrt(G.wt), 1., 1.]


def system(u, ref):
    """equations and derivative; unknown: wave, t = ln f, c = ln(period)"""
    N, E, one = G.N, G.ev(G.t+1/n), np.array([1, 1, 0, 1, 1])
    l, t, c = u[:N], u[N], u[N+1]
    dl = (G.D@ref)*G.wt
    dl /= np.linalg.norm(dl)
    o, J, P, st = block.chain(G, l, par(t)[0]+c*one)
    A = np.zeros((N+1, N+2))
    A[:N, :N], A[N, :N] = np.eye(N)-E@J, dl
    A[:N, N] = -E@(block.chain(G, l, par(t+1e-4)[0]+c*one)[0]-o)/1e-4
    A[:N, N+1] = -E@P
    return np.r_[l-E@o, dl@(l-ref)], A*W


def correct(u, ref):
    for _ in range(12):
        r, A = system(u, ref)
        nr = np.abs(r).max()
        if nr < 1e-9 or not np.isfinite(nr) or nr > 1e3:
            break
        u = u-W*(A.T@np.linalg.solve(A@A.T, r))
    return u, nr


m0 = R0[0]
need = float(mp.mpf(m0[0])/2/min(mp.mpf(m0[2]), mp.mpf(m0[4])))
print('muS/(2 min(muI, muR)) = %.4g at f = 1. (Z) in its simple form needs this <= 1' % need)
u0, nr = correct(np.r_[l, 0., np.log(float(d['T']))], l)
for sign in (1, -1):
    u, v, h, top, k = u0, None, .05, 0., 0
    print('start with f', 'rising' if sign > 0 else 'falling', flush=True)
    while k < int(os.environ.get('KMAX', '60')) and h > 1e-4:
        r, A = system(u, u[:G.N])
        w = np.linalg.svd(A, full_matrices=True)[2][-1]
        w = w*np.sign(w[G.N]*sign if v is None else w@v)
        u1, nr = correct(u+W*h*w, u[:G.N])
        if nr > 1e-8 or np.abs(u1-u)[:G.N].max() > .8:
            h /= 2
            continue
        u, v = u1, w
        h = min(1.4*h, .5)
        x, t = u[:G.N], u[G.N]
        top = max(top, t)
        k += 1
        if k % 4 == 0:
            print('  f = %-10.5g  muS/(2 min) = %-9.4g  period %.4f  amplitude H %.4f  ln phi %.2f..%.2f' % (
                np.exp(t), need/np.exp(t), np.exp(u[-1]), G.H(x), x.min(), x.max()), flush=True)
        if x.min() < -9 or np.ptp(x) < .2 or t < -12:
            break
    print('  largest f on this side %.5g, needed for (Z) %.4g' % (np.exp(top), need), flush=True)
