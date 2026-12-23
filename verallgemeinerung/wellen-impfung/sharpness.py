"""Numerical check of SATZ.md (a hint, not evidence).
1. Condition (B) fails for the Gamma curve  =>  the R0 given by the proof is unstable without vaccination.
2. Vaccination on top never destabilises when (B) holds: see theorem_check.py.
3. Long run of the exact example."""
import numpy as np
from scipy.integrate import solve_ivp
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

K, tau = 10, 5.0
def rhs(t, u, p):
    i = np.exp(u[0]); s = 1 - i - u[1:].sum()
    return np.concatenate([[2 * s - 1, i + p * s - u[1] / tau], (u[1:-1] - u[2:]) / tau])
for p in (0, .005, .018):
    i = (1 - 1 / 2 - p * 50 / 2) / 51
    u0 = np.concatenate([[np.log(i) + .1], np.full(K, tau * (i + p / 2))])
    q = solve_ivp(rhs, (0, 24000), u0, args=(p,), method="LSODA", rtol=1e-9, atol=1e-12, t_eval=np.linspace(12000, 24000, 120001))
    y = np.exp(q.y[0]) * 100
    a, b = y[:60000], y[60000:]
    pk = np.nonzero((y[1:-1] > y[2:]) & (y[1:-1] >= y[:-2]))[0]
    per = np.diff(q.t[pk + 1]).mean() if y.max() > 1.001 * y.min() and len(pk) > 2 else float("nan")
    print(f"p={p}: equilibrium {100*i:.3f} % | late mean {b.mean():.3f} peak {b.max():.3f} trough {b.min():.5f} | window before: peak {a.max():.3f} trough {a.min():.5f} | period {per:.1f}")
