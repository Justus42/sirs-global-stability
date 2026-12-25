"""Test of the lemma: if g >= w(1+c) + J b (1+1/c) at every age (one constant c > 0), then dPhi/dJ <= 0.
Random step profiles on the boundary of the condition; also shows that the sign can flip when it is violated."""
import numpy as np
from kohorte import cohort
from beispiele import EX
rng = np.random.default_rng(0); worst = [0, 0]
for _ in range(3000):
    k = rng.integers(2, 9); da = np.exp(rng.normal(0, 1.5, k)); lam = np.exp(rng.normal(0, 3, k)); w = np.exp(rng.normal(0, 3, k))
    c = np.exp(rng.normal(0, 1)); g = w*(1+c)+lam*(1+1/c)
    x, I = cohort(1., da, lam, g, w); worst = [max(worst[0], x[:, 2].max()), max(worst[1], (x[:, 3]/(x[:, 1]+1e-300))[1:].max())]
print('max P = J ds/dJ: %.2e, max Q/i: %.2e  (both must be <= 0 up to rounding)' % tuple(worst)); assert worst[0] < 1e-10 and worst[1] < 1e-8
L, b, g, w, h = map(np.array, EX['zweifach geweitet'])
x, _ = cohort(1., L, b, g, w); print('condition violated (example): max Q = %.3g > 0' % x[:, 3].max()); assert x[:, 3].max() > 0
