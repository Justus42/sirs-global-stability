"""Pruefer, PR 332, Abschnitt 7: lokale Bedingung (8) fuer gamma(a)=1-exp(-a^2), dazu eine exponentielle Schutzphase mit Rate h davor (h=inf im PR). Eigene Quadratur."""
import numpy as np
from scipy.special import erf
Gam = lambda a: a-np.sqrt(np.pi)/2*erf(a)
def GK(F, w, A=6., n=600001):
    a = np.linspace(0, A, n); d = a[1]; W = np.ones(n)*d; W[1:-1:2] *= 4/3; W[2:-1:2] *= 2/3; W[[0, -1]] /= 3
    E = np.exp(-F*Gam(a)-1j*w*a); c = np.concatenate([[0], np.cumsum((E[1:]+E[:-1])/2)*d]); g = 1-np.exp(-a*a)
    return (W*E).sum(), (W*g*np.exp(1j*w*a)*(c[-1]-c)).sum()
for F, w in ((54.6, 17.7),):
    G, K = GK(F, w); print('F', F, 'w', w, '|G|^2/|FK|^2-1 =', abs(G)**2/abs(F*K)**2-1)
    for h in (100, 1000, 1e4, 1e5):
        z = 1j*w; print('   Schutzphase Exp(%g):' % h, abs(1/(h+z)+h/(h+z)*G)**2/abs(F*h/(h+z)*K)**2-1)
