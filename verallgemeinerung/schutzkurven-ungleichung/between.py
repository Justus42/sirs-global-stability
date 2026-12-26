"""Intermediate inequality <J ln S> <= <J><ln S>: explicit violation when p(0+)*E zeta < 1 (p = density of zeta).
Excursion from a constant state (S0, J0): no infections for a while (gap), one pulse down to S = exp(-L), hold there for a time eps,
let S recover, stay at S0 afterwards.  In a very long period the sign of <J><ln S> - <J ln S> is the sign of
I = int (1 - J/J0) ln(S/S0) dt.  P is piecewise linear on the grid, so S is exact for equal
pulses at the grid points.  In the holding phase the pulses stand for a continuous J: error O(h), hence two values of h.
usage: between.py"""
import numpy as np
from math import exp, log


def mlog(a, b):                                   # mean of ln over the segment between a and b
    return log((a+b)/2) if abs(a-b) < 1e-7*(a+b) else (b*log(b)-a*log(a))/(b-a)-1


def excursion(p, h, S0, gap, L, eps, total):
    """p[k]: probability that zeta lies in ((k)h,(k+1)h), uniformly there."""
    K = len(p); T = h*(p @ (np.arange(K)+.5)); P = np.r_[1., 1-np.cumsum(p)]; P[-1] = 0
    PK = P[:K]; M0 = (1-S0)/PK.sum()              # equal pulses at every grid point leave S = S0 right after each pulse
    n = int(total/h); M = np.full(n+K, M0); I = 0.; low = exp(-L); g = round(gap/h); e = max(1, round(eps/h)); Sp = S0
    base = mlog(S0, S0+M0)                        # background sawtooth
    J0 = M0/h
    for i in range(K, n+K):
        loss = M[i-K:i][::-1] @ p; Sm = Sp+loss   # S just before the pulse at grid point i
        k = i-K; tgt = Sm if k < g else (low if k < g+e else S0)
        new = min(Sm, tgt); M[i] = Sm-new; seg = mlog(Sp, Sm)
        if g < k < g+e:                           # holding phase: S = low is constant and J = p*J is continuous there
            I += h*(1-M[i]/M0)*(-L-base)
        else:
            I += h*(seg-base)-(M[i]/J0*(mlog(new, Sm)-base) if M[i] > 0 else 0)
        Sp = new
    return I, T, p[0]/h*T, M[-1]/M0


def dens(name, h):
    if name == 'triangle P=max(1-t,0)': K = round(1/h); return np.ones(K)/K
    t = np.arange(round(30/h)+1)*h
    C = {'P=exp(-t)': lambda: -np.expm1(-t),
         'gamma k=2': lambda: 1-np.exp(-2*t)*(1+2*t),
         'SIRS, rates 1 and 5': lambda: 1-(5*np.exp(-t)-np.exp(-5*t))/4,
         'convex, not log-convex: (max(1-t,0)+exp(-t))/2': lambda: 1-(np.maximum(1-t, 0)+np.exp(-t))/2}[name]()
    q = np.diff(C); return q/q.sum()


if __name__ == '__main__':
    print('I < 0 means: the intermediate inequality is violated.  Control: P=exp(-t), where it is a theorem.')
    for nm, gap in [('P=exp(-t)', 3), ('triangle P=max(1-t,0)', 1), ('gamma k=2', 1.5), ('SIRS, rates 1 and 5', 2), ('convex, not log-convex: (max(1-t,0)+exp(-t))/2', 3)]:
        for h in (.01, .0025):
            for L in (10, 100, 300):
                I, T, c, back = excursion(dens(nm, h), h, .05, gap, L, .3, 12)
                print(f'{nm:48s} h={h} p(0)T={c:.3f} L={L:3d}  I={I: .4f}   J/J0 at the end {back:.5f}')
