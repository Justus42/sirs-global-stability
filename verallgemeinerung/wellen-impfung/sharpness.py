"""Numerical check of SATZ.md (a hint, not evidence).
1. Condition (B) fails for the Gamma curve  =>  the R0 given by the proof is unstable without vaccination.
2. Vaccination on top never destabilises when (B) holds: see theorem_check.py."""
import numpy as np
from model import surv, unstable

r = np.random.default_rng(5); hit = miss = 0
while hit + miss < 300:
    G = 10**r.uniform(.8, 3); k = 10**r.uniform(.5, 2)
    w = np.linspace(1e-3, 40 / G, 20000); D = 1 + surv(1j * w, G, k)
    if D.real.min() > -1e-2: continue
    # roots on the axis: Re D = 0; F = w / (-Im D) there; unstable F lies between two such values
    j = np.nonzero(D.real[1:] * D.real[:-1] < 0)[0]
    F = w[j] / -D.imag[j]
    test = np.sqrt(F.min() * F.max())
    if unstable(1 + test * (1 + G), G, k) > 0: hit += 1
    else: miss += 1
print("condition fails: unstable R0 found", hit, "not found", miss)
