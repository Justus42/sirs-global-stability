"""Positive control for certificate.py: sigma = 3 > 1 on the branch where S grows with F (rho > 1, two equilibria, (*) cannot hold)."""
import numpy as np, certificate as ce
for F in (.05, .2, 1, 3, 10):
    c, d, s = 50., 1., 3.; p = 1/(d+s*F); x = d*p/F; n = x+p+1/c; x /= n; p /= n; rho = x+s*p; z = 1-x-p
    A = np.array([[-d*p/x**2+c/(s*p), -1/rho], [d/x+c/(s*p)+c*z/(s*p*p), -s/rho]]); k, C = np.linalg.solve(A, [c-rho*d*p/x**2, c+rho*d/x])
    lp = np.sort(np.concatenate([np.log(p)+np.linspace(-2, 2, 100001), -np.logspace(-9, 2, 4001)])); lp = lp[lp <= 0]; qe = np.log(x)-np.log(p)/s
    print('F', F, 'rho', round(rho, 3), 'C', round(C, 3), 'gap', [float(f'{up-lo:.3g}') for dq in (-.3, -.1, .1, .3) for lo, up in [ce.interval(c, d, s, rho, qe+dq, C, lp)]])
