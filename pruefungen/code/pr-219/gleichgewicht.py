"""Eigenvalues at the equilibrium with infection of the example with 600 cities, one 6x6 block per rotation number. usage: gleichgewicht.py net.json"""
import json, sys, numpy as np
from ring import Ring
N = json.load(open(sys.argv[1])); n = 300; R = Ring(N['M'], N['C'], N['WMC'], N['WCM'], 3); J = R.jac(0, np.ones(18)).toarray(); w = -9e99
for k in range(n):
    B = np.zeros((6, 6), complex); z = np.exp(-2j*np.pi*k/n)
    for i in range(6):
        for j in range(6): B[i, j] = J[3*i+1, 3*j+1]+z*J[3*i+1, 3*j]
    w = max(w, np.linalg.eigvals(B).real.max())
print('largest real part of all 1800 eigenvalues: %.3g' % w)
