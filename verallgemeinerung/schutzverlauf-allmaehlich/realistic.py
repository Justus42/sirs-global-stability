"""Small disturbances, constant infectivity during an infectious period (mean 1, Erlang m), then protection of mean length T.
Mean protection curve: gamma survival function of shape k.  'jump': each person loses it at once at a gamma time.
'gradual': everybody has exactly this curve. Largest shape k (integer) for which the equilibrium is stable. Nyquist count, floating point."""
import numpy as np
from scipy.special import gammaincc, gammaln


def curves(k, T, n=9000):
    A = T*(1+14/np.sqrt(k)+14/k); t = np.linspace(0, 1, n+1); a = A*t**1.5
    return a, 1-gammaincc(k, a*k/T)


def unstable(k, T, R0, m, kind, nw=1400):
    Ih = lambda z: (1+z/m)**(-m)
    w = np.logspace(-4.5, 2.5, nw)/1.; z = 1j*w; I = Ih(z); lam = (1-I)/z; lim = lambda f: f
    if kind == 'jump':
        F = (R0-1)/(1+T); N = 1+F*((1-I*(1+z*T/k)**(-k))/z)-lam; z1 = N
        ph = np.unwrap(np.angle(z1)); return abs(ph[-1]-ph[0]) > np.pi
    a, g = curves(k, T); da = np.diff(a); gm = (g[1:]+g[:-1])/2; G0 = np.concatenate([[0], np.cumsum(gm*da)]); M = (a[1:]+a[:-1])/2
    Gm = (G0[1:]+G0[:-1])/2
    def mass(F): return 1+np.exp(-F*Gm)@da+np.exp(-F*G0[-1])/F     # after the last age g=1
    lo, hi = -14., 8.
    for _ in range(60):
        mid = (lo+hi)/2; lo, hi = (mid, hi) if np.exp(mid)*mass(np.exp(mid)) < R0 else (lo, mid)
    F = np.exp(lo); sv = np.exp(-F*Gm); tl = np.exp(-F*G0[-1]); D = np.empty(nw, complex)
    for i, zz in enumerate(z):
        e = np.exp(-zz*M)*np.sinc(w[i]*da/2/np.pi)*da; c = sv*e; tail = tl*np.exp(-zz*a[-1])/(F+zz); gh = c.sum()+tail
        up = gh-np.cumsum(c)+c/2; K = (gm*np.conj(e)*up).sum()+tl/(F*(F+zz))
        D[i] = (1-I[i])/zz+I[i]*gh-F*lam[i]*K
    ph = np.unwrap(np.angle(D*(z+1))); return abs(ph[-1]-ph[0]) > np.pi


if __name__ == '__main__':
    import sys
    T = float(sys.argv[1]); ks = [1, 2, 3, 4, 6, 8, 12, 20, 40, 80, 160]
    for m in (1, 4):
        for R0 in (1.5, 2, 3, 5):
            print(f'T={T} m={m} R0={R0}', *[kind+': unstable for k in '+str([k for k in ks if unstable(k, T, R0, m, kind)]) for kind in ('jump', 'gradual')], sep='  ', flush=True)
