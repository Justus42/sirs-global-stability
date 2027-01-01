"""Small disturbances, any infectivity profile. Fully protected for an Exp(c) time (c = inf: none), then everybody the same
susceptibility g(a).  Stable for every profile iff |Ghat(iw)| >= F |Khat(iw)| for all F, w (../schutzverlauf-klasse/SATZ.md, 7).
Prints the smallest |G|^2/|F K|^2 - 1, recomputed on a finer grid. Floating point."""
import numpy as np


def ratio(g, F, w, c, A, n=4000):
    # graded grid on [0, A]
    t = np.linspace(0, 1, n+1); a = A*t**2; da = np.diff(a); m = (a[1:]+a[:-1])/2
    gm = g(m); Gam = np.concatenate([[0], np.cumsum(gm*da)]); S = np.exp(-F*Gam)
    Sm = np.exp(-F*(Gam[:-1]+gm*da/2)); e = np.exp(-1j*w*m)*np.sinc(w*da/2/np.pi)*da
    cell = Sm*e; gh = cell.sum(); tail = gh-np.cumsum(cell)+cell/2
    K = (gm*np.conj(np.exp(-1j*w*m))*np.sinc(w*da/2/np.pi)*da*tail).sum()
    G = gh if np.isinf(c) else (1+c*gh)/(c+1j*w)
    return abs(G)**2/abs(F*K)**2-1


def scan(g, c, nF=22, nw=40, top=5):
    best = (np.inf,)
    for F in np.exp(np.linspace(-3, top, nF)):
        # survival negligible at A
        A = 1.
        while F*np.trapezoid(g(np.linspace(0, A, 400)), np.linspace(0, A, 400)) < 32: A *= 1.3
        for w in np.exp(np.linspace(-2.5, 4, nw)):
            r = ratio(g, F, w, c, A)
            if r < best[0]: best = (r, F, w, A)
    r, F, w, A = best
    return ratio(g, F, w, c, A, 32000), F, w


fam = {'1-exp(-a)': lambda a: -np.expm1(-a), 'min(a,1)': lambda a: np.minimum(a, 1), 'sqrt, cap 1': lambda a: np.minimum(np.sqrt(a), 1),
       'a/(1+a)': lambda a: a/(1+a), 'max .2 + exp': lambda a: 1-.8*np.exp(-a), 'two slopes .8/5': lambda a: np.minimum(np.minimum(a*.8/.2, .8+(a-.2)*.04), 1),
       'two slopes .3/5': lambda a: np.minimum(np.minimum(a*.3/.05, .3+(a-.05)*.14), 1),
       'CONTROL 1-(1+a)exp(-a)': lambda a: 1-(1+a)*np.exp(-a), 'CONTROL 1-exp(-a^2)': lambda a: -np.expm1(-a*a)}
if __name__ == '__main__':
    for name, g in fam.items():
        print(f'{name:24s}', *[f'c={c}: {r: .1e} (F={F:.2g},w={w:.2g})' for c in (np.inf, 30, 5, 1, .2) for r, F, w in [scan(g, c)]], sep='  ', flush=True)
