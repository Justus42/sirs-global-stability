"""Direct check of the bookkeeping, floating point, small A where all sums are short: P from its definition, S = 1 - P*J with a narrow
box pulse instead of a point mass, Fourier transform by summation; compared with the closed forms used in the certificates."""
import numpy as np
A, w, s, pi = 3., .3, .1, np.pi
q = np.tanh(A); n = np.arange(1, 6001, 2); c = q**n/n; c /= c.sum(); d = 1/(1+A*w)
tri = lambda y: np.where(y < -1, 0, np.where(y < 0, (1+np.clip(y, -1, 0))**2/2, 1-(1-np.clip(y, 0, 1))**2/2))
tail = np.r_[np.cumsum(c[::-1])[::-1], 0]


def P(t):
    t = np.atleast_1d(t); j = np.clip(np.floor((t+1)/2).astype(int), 0, len(c)-1)  # bumps do not overlap: t lies near the odd number 2j+1 or 2j-1
    lat = tail[np.minimum(j+1, len(c))]+c[j]*(1-tri((t-n[j])/w))+np.where(j > 0, c[j-1]*(1-tri((t-n[j-1])/w)), 0)
    return (1-d)*lat+d*np.exp(-pi*t)


for om in [.5, 2, 3.2, 4, 6, 9.5, 11]:
    a = (1-d)*(c*np.sin(n*om)).sum()*(np.sin(w*om/2)/(w*om/2))**2/om+d*pi/(om*om+pi*pi)
    N = 400000; L = 4000.; t = (np.arange(N)+.5)*L/N
    Pt = P(t)
    print(f'omega={om:5.1f}  closed form {a:.6f}  quadrature of P {np.sum(Pt*np.cos(om*t))*L/N:.6f}')
eta = 2e-3; x = (np.arange(4000)+.5)/4000*2                        # pulse smeared over (0, eta)
tot = P(2*np.arange(0, 3000)).sum(); m = 1/(s+tot)
Sx = np.array([1-m*P(xx+2*np.arange(1500)).sum() for xx in x])
u = (np.arange(40)+.5)/40*eta
Su = np.array([1-m*(P(uu+2*np.arange(1, 1500)).sum()+uu/eta) for uu in u])   # inside the pulse, P=1 up to O(eta)
direct = np.log(Sx).mean()+np.log(np.mean(m/2/Su))-np.log(m/2)
F = lambda t: (1-d)*tri((t-1)/w)+d*(1-np.exp(-pi*t))/(1-np.exp(-2*pi))
print('Psi from the definition', direct, ' closed form', np.log(s+F(x)).mean()+np.log(np.log(1+1/s)))
