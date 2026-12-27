# Independent numerics for pull request 350, own code, no error bounds: a hint, not a proof. Needs mpmath, about 20 seconds.
from mpmath import mp, mpf, matrix, expm, exp, sqrt, findroot, nstr
import random
mp.dps = 40
def step(x, lam, g, w, t):
    return expm(matrix([[-lam, 0, w], [lam, -g, 0], [0, g, -w]])*t, method='taylor')*x

print('1. The example of `short_example`: susceptibility 1 up to age 2, then 0.9, infectivity from age 3, ages up to 4')
g, w, n = mpf(365)/14, mpf(2), 40
def integral(f):   # Simpson, int_3^4 of 3 g (4 - x) f(x)
    h = mpf(1)/n; c = [1]+[4, 2]*(n//2-1)+[4, 1]
    return 3*g*h/3*sum(ci*(1-j*h)*f[j] for j, ci in enumerate(c))
def F(J):          # pressure that the infected under the pressure J exert
    x = step(step(matrix([1, 0, 0]), J, g, w, mpf(2)), J*mpf(9)/10, g, w, mpf(1)); f = [x[1]]
    M = expm(matrix([[-J*mpf(9)/10, 0, w], [J*mpf(9)/10, -g, 0], [0, g, -w]])/n, method='taylor')
    for _ in range(n): x = M*x; f.append(x[1])
    return integral(f)
A = lambda x: ((1-exp(-2*g))*exp(-g*(x-2)) + mpf(9)/10*(1-exp(-g*(x-2))))/g
print('  R0 =', nstr(integral([A(3+mpf(j)/n) for j in range(n+1)]), 8))
J = findroot(lambda J: F(J)-J, (mpf('0.3'), mpf('1.5')), solver='anderson')
print('  equilibrium: largest force of infection J =', nstr(J, 8), ' J * int b =', nstr(J*mpf('3.8'), 6), ' bound (sqrt g - sqrt 2)^2 =', nstr((sqrt(g)-sqrt(w))**2, 6))
grid = [mpf(10)**(mpf(k)/4) for k in range(-12, 9)]; phi = [F(x)/x for x in grid]
print('  F(J)/J falls on the grid 0.001..100:', all(b < a for a, b in zip(phi, phi[1:])), ' bound for F(J)/J = 1:', sum((a > 1) != (b > 1) for a, b in zip(phi, phi[1:])), 'crossing')

# M = 1 is the lemma. M > 1 is the control: there the search must find violations
print('2. The lemma: largest i(k J)/(k i(J)) - 1 for random profiles with force of infection at most M * (sqrt g - sqrt w)^2')
mp.dps = 25
def worst(M, N, seed):
    rng = random.Random(seed); out = None
    for _ in range(N):
        w0 = mpf(1); g0 = mpf(10)**rng.uniform(0.35, 1.7); B = M*(sqrt(g0)-sqrt(w0))**2; k = 1+mpf(10)**rng.uniform(-1, 1)
        x = y = matrix([1, 0, 0])
        # a short step, a short one at the bound, and a long low one, as in `sharp`
        t3 = rng.uniform(0.3, 5); low = mpf(10)**rng.uniform(-4, 0)*exp(-mpf(t3))
        for lam, t in ((min(B, k*mpf(10)**rng.uniform(-1, 1)), rng.uniform(0.05, 1)), (B, 10**rng.uniform(-3, 0)), (min(B, low), t3)):
            t = mpf(t)
            x = step(x, lam/k, g0, w0, t); y = step(y, lam, g0, w0, t)
            q = y[1]/(k*x[1])-1
            if out is None or q > out: out = q
    return out
for M in (mpf(1), mpf(3), mpf(10), mpf(100), mpf(1000)): print('  M =', nstr(M, 5), ':', nstr(worst(M, 300, 7), 5))
