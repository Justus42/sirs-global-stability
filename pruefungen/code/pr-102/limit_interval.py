"""Section 6, example of limit.py: rigorous interval bound (python-flint/Arb) that mean h(phi) < mean h(v) on the periodic orbit.

City: muS = 1/100, muI = muR = 1/100000, gamma = delta = 1, nu = 0, x* = 1/5; phi = 1 for 50, then 1/1000 for 10 time units.
All numbers are balls with exact rational data. On a step of length s, y' >= -r y gives
    y_k e^{-rs} <= y <= y_{k+1} e^{rs},
so h(v) has an explicit lower bound on the step; h >= 0. Sum over all steps = lower bound of the integral over one period."""
from flint import arb, arb_mat, fmpq, ctx
ctx.prec = 200
mS, mI, g, d, X = fmpq(1, 100), fmpq(1, 100000), fmpq(1), fmpq(1), fmpq(1, 5); mR = mI
r, e = g + mI, d + mR; Y = (1 - X)*mS*e/(r*e - g*d); F = r*Y/X                 # nu = 0: x0 = 1
print('y* =', Y, ' F* =', F, ' check z*:', mS*(1 - X) + d*g*Y/e - r*Y == 0)
h = lambda q: q - 1 - q.log()


def flow(f, t): return (arb_mat(4, 4, [arb(c)*arb(t) for c in
    [-mS - F*f, 0, d, mS,   F*f, -r, 0, 0,   0, g, -e, 0,   0, 0, 0, 0]])).exp()


def orbit(phases):                                                             # periodic state at the start of the first phase
    P = arb_mat(4, 4, [int(i == j) for i in range(4) for j in range(4)])
    for f, T in phases: P = flow(f, T)*P
    A = arb_mat(3, 3, [(1 if i == j else 0) - P[i, j] for i in range(3) for j in range(3)])
    s = A.solve(arb_mat(3, 1, [P[i, 3] for i in range(3)]))                    # solve proves invertibility, so the orbit exists and is unique
    return arb_mat(4, 1, [s[0, 0], s[1, 0], s[2, 0], 1])


def bounds(phases, m):
    s = orbit(phases); lo = up = hf = total = arb(0)
    for f, T in phases:
        dt = T/m; E = flow(f, dt); q = (arb(r)*arb(dt)).exp()
        for _ in range(m):
            v0 = s[1, 0]/arb(Y); s = E*s; v1 = s[1, 0]/arb(Y); a, b = v0/q, v1*q     # v in [a, b] on this step
            ha, hb = h(a), h(b); up += arb(dt)*ha.max(hb)
            if bool(a > 1): lo += arb(dt)*ha
            elif bool(b < 1): lo += arb(dt)*hb
        hf += arb(T)*h(arb(f)); total += arb(T)
    return hf/total, lo/total, up/total


ph = [(fmpq(1), fmpq(50)), (fmpq(1, 1000), fmpq(10))]
hf, lo, up = bounds(ph, 6000)
print('orbit start (x, y, z):', [orbit(ph)[i, 0].str(12) for i in range(3)])
print('mean h(phi) =', hf.str(12), '  mean h(v) in [', lo.str(8), ',', up.str(8), ']')
print('proved mean h(phi) < mean h(v):', bool(hf < lo))
hf, lo, up = bounds([(fmpq(2), fmpq(50)), (fmpq(1, 2), fmpq(50))], 6000)
print('control phi = 2, 1/2 (50 each): mean h(phi) =', hf.str(8), ' mean h(v) in [', lo.str(8), ',', up.str(8), ']  proved <:', bool(hf < lo))
# (K) and (B) in this city
b = r - e; tau = (arb(b) + arb(b*b + 4*g*d).sqrt())/arb(2*g)
print('(K) fails:', bool(arb(g)*tau > arb(g + mI - mS)), '  (B) fails, delta z* > 2 muS x*:', d*g*Y/e > 2*mS*X)
