"""Independent look at the stored solution: evaluates a, v, P and their derivatives with 40 digits at random times
and inserts them into the limit equations.  No proof, but it shares no code with limit_proof.py."""
import random
import numpy as np
from mpmath import mp, mpf, mpc, expjpi, pi
mp.dps = 40
d = np.load('results/sol_200.npz')
n, m, c, lam = 200, mpf(399)/10, mpf(5694)/10000, mpf(float(d['lam']))
A = {k: [mpc(complex(z)) for z in d[k]] for k in 'avP'}
K = len(A['a'])//2


def ev(name, t):
    w, f, g = expjpi(2*t), mpc(0), mpc(0)
    z = w**(-K)
    for i, x in enumerate(A[name]):
        f += x*z
        g += 2j*pi*(i-K)*x*z
        z *= w
    return f, g


random.seed(1)
worst = [mpf(0)]*4
for t in [mpf(0)]+[mpf(random.random()) for _ in range(40)]:
    (a, da), (v, dv), (P, dP) = (ev(k, t) for k in 'avP')
    q = ev('P', t+mpf(1)/n)[0]*ev('a', t+mpf(1)/n)[0]
    r = [da-lam*m*a*(q-a), dv-lam*m*(1-q*v), dP-lam*c*P*(v-P), a*v-1]
    worst = [max(x, abs(y)) for x, y in zip(worst, r)]
    assert a.real > 0 and v.real > 0 and P.real > 0
print('largest residuals at 41 times: a %s, v %s, P %s, a*v-1 %s' % tuple(mp.nstr(x, 3) for x in worst))
