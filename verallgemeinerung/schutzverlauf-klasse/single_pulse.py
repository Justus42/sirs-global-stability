"""Inequality (*) for gradually rising susceptibility g(a), one force pulse of strength theta per period L (direct quadrature).
Psi = <ln S> + ln<F> - ln<J>; (*) says Psi >= 0. Scan over L and theta, then print the smallest Psi."""
import numpy as np
gx, gw = np.polynomial.legendre.leggauss(40); gx = (gx+1)/2; gw = gw/2


def psi(g, L, th):
    K = int(60/L)+int(60/th)+5                       # ages kL after infection
    k = np.arange(1, K+1); H = np.cumsum(g(k*L))*th   # hazard met at pulses 1..k
    U = np.concatenate([[1.], np.exp(-H)])[:K]        # alive in ((k-1)L, kL)
    J = 1/U.sum()                                     # mass infected per pulse
    S = np.array([(g((k-1+x)*L)*U).sum() for x in gx])*J
    return (gw*np.log(S)).sum()+np.log(th/J)


G = {'1-exp(-a)': lambda a: 1-np.exp(-a), 'min(a,1)': lambda a: np.minimum(a, 1), '1-exp(-a^1.5)': lambda a: 1-np.exp(-a**1.5),
     '1-(1+a)exp(-a)': lambda a: 1-(1+a)*np.exp(-a), '1-exp(-a^2)': lambda a: 1-np.exp(-a*a)}
for n, g in G.items():
    r = min((psi(g, L, th), L, th) for L in np.exp(np.linspace(-3, 1.5, 46)) for th in np.exp(np.linspace(-3, 4.5, 46)))
    print(f'{n:16s} smallest Psi {r[0]: .5f} at L={r[1]:.3g} theta={r[2]:.3g}')
