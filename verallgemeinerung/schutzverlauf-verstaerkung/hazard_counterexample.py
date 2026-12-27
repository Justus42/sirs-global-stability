"""Never-rising risk is not enough: I~Exp(1/4), D with risk 1/2 up to time 1 and 1/20 afterwards. Interval arithmetic (python-flint).
E exp(i w D) = h1 (1-e^{(iw-h1)})/(h1-iw) + e^{(iw-h1)} h2/(h2-iw),  E exp(i w I) = c/(c-iw).  Second route: numerical integration."""
from flint import acb, arb, fmpq
import numpy as np
c, h1, h2, w = (arb(fmpq(*q)) for q in ((1, 4), (1, 2), (1, 20), (9, 2)))
i = acb(0, 1); e = (i*w - h1).exp()
phiD = h1*(1 - e)/(h1 - i*w) + e*h2/(h2 - i*w)
phi = phiD*c/(c - i*w)
print('E sin(w zeta) =', phi.imag, '  negative:', phi.imag < 0)
print('E cos(w D)    =', phiD.real)
P_D = (1 - phiD)/(-i*w)                       # transform of P(D>t) at z=-iw
P = (1 - phi)/(-i*w)
print('formula c(E cos wD + c Re P_D)/(c^2+w^2) - Re P contains 0:', (c*(phiD.real + c*P_D.real)/(c*c + w*w) - P.real).contains(0))
t = np.linspace(0, 400, 8000001); PD = np.where(t < 1, np.exp(-t/2), np.exp(-.5 - (t - 1)/20)); dt = t[1] - t[0]
dD = np.where(t < 1, .5, .05)*PD; W = np.ones_like(t); W[0] = W[-1] = .5
f = np.sum(W*dD*np.exp(4.5j*t))*dt*.25/(.25 - 4.5j)
print('second route  E sin(w zeta) ~', f.imag)
