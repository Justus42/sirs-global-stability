"""Gradually rising susceptibility g(a) (same for everybody): is |Ghat(iw)| >= F |Khat(iw)| for all F, w?
G(a)=exp(-F Gam(a)), K(u)=int g(a) exp(-F Gam(a+u)) da, Gam=int g. If it fails, some infectivity profile makes the equilibrium unstable.
Prints the smallest |G|^2/|FK|^2-1 on two grids. Floating point."""
import numpy as np


def ratio(g, F, w, A, n):
    d = A/n; a = np.arange(n+1)*d; ga = g(a)
    ci = lambda f: np.concatenate([[0], np.cumsum((f[1:]+f[:-1])/2)*d])
    G = np.exp(-F*ci(ga)); e = np.exp(-1j*w*a)
    I = G*ci(ga*np.conj(e))*e; tr = lambda f: (f.sum()-(f[0]+f[-1])/2)*d
    return abs(tr(G*e))**2/abs(F*tr(I))**2-1


fam = {'1-exp(-a)': lambda a: 1-np.exp(-a), 'min(a,1)': lambda a: np.minimum(a, 1), '1-exp(-a^1.5)': lambda a: 1-np.exp(-a**1.5),
       '1-(1+a)exp(-a)': lambda a: 1-(1+a)*np.exp(-a), '1-exp(-a^2)': lambda a: 1-np.exp(-a*a),
       '1-(1+a+a^2/2)exp(-a)': lambda a: 1-(1+a+a*a/2)*np.exp(-a)}
for name, g in fam.items():
    v, F, w = min((ratio(g, F, w, 8+30/F, 6000), F, w) for F in np.exp(np.linspace(-.5, 4, 16)) for w in np.exp(np.linspace(-1, 3, 33)))
    print(f'{name:22s} {v: .5f} at F={F:.3g} w={w:.3g}, finer grids {ratio(g,F,w,8+30/F,24000): .6f} {ratio(g,F,w,8+30/F,96000): .6f}', flush=True)
