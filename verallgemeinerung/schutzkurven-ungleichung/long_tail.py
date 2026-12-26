"""How long a tail does a violation need?  One pulse per period, zeta up to kmax periods, best P by linear programming (see one_pulse.py).
Tail: probability of cell i in period k is piecewise linear in k on geometrically spaced nodes; generating functions are summed in closed form
with 400-bit arithmetic (python-flint).  Re Phat >= 0 is imposed on a frequency grid that is geometric around every multiple of 2 pi.
usage: long_tail.py N kmax s"""
import os; os.environ['OMP_NUM_THREADS'] = '1'
import sys
import numpy as np
from flint import acb, arb, ctx
from scipy.optimize import linprog
from common import lnm
ctx.prec = 400


def main(N, kmax, s):
    nd = list(range(7))
    while nd[-1] < kmax: nd.append(int(nd[-1]*1.6)+1)
    B = len(nd); up = [0]+[nd[b]-nd[b-1] for b in range(1, B)]; dn = up[1:]+[0]
    mass = np.array([1+max(u-1, 0)/2+max(d-1, 0)/2 for u, d in zip(up, dn)])

    def hats(x):                                  # sum_k hat_b(k) exp(ikx)
        z = acb(0, arb(x)).exp(); r = z/(1-z)**2; pw = [z**a for a in nd]; out = []
        for b in range(B):
            v = 1/(1-z) if b == 0 else pw[b-1]*r/up[b]-pw[b]*r/up[b]
            v += pw[b+1]*r/dn[b]-pw[b]*r/dn[b] if b < B-1 else -pw[b]*z/(1-z)
            out.append(complex(v))
        return np.array(out)
    rows = []; i = np.arange(N)+.5
    for d in np.geomspace(.05/(N*kmax), np.pi/N, int(12*np.log10(kmax)+25)):
        h = hats(N*d)
        for n in range(N//2+1):
            for sg, hh in ((1, h), (-1, h.conj())):
                th = 2*np.pi*n/N+sg*d
                if 0 < th <= np.pi+1e-12: rows.append(np.imag(hh[:, None]*np.exp(1j*th*i)[None]).ravel())
    rows += [np.imag(mass[:, None]*np.exp(2j*np.pi*n/N*i)[None]).ravel() for n in range(1, N//2+1)]
    K = B*N; A = np.array(rows)/np.repeat(mass, N); C = np.array([(np.arange(K) % N) < j for j in range(N+1)], float)
    g = ((np.arange(K) % N)-N/2+.5)**2; best = 9.
    for it in range(60):
        g = g-g.mean(); r = linprog(g/np.abs(g).max(), A_ub=-A, b_ub=np.zeros(len(A)), A_eq=np.ones((1, K)), b_eq=[1.], method='highs')
        if r.x is None: break
        F = C@r.x; v, va, vb = lnm(s+F[:-1], s+F[1:]); val = v.mean()+np.log(np.log1p(1/s))
        if val > best-1e-10: break
        best = val; d = np.zeros(N+1); d[:-1] += va; d[1:] += vb; g = d@C
    print(f'N={N:2d} zeta <= {kmax:.0e} periods, s={s}: smallest Psi {best:.4f}', flush=True)


if __name__ == '__main__': main(int(sys.argv[1]), int(float(sys.argv[2])), float(sys.argv[3]))
