# Independent numerics for pull request 316: exact cohorts by matrix exponentials, own code, 60 digits.
# x = (s, i, r), pressure J*b with b = 1 up to a1, L up to a2, eps up to omega; infectivity only from age T on.
# delta = 1, gamma = c. The table is a hint, not a proof; c = 2 and c = 1.5 are the control, there nothing may be found.
# Needs mpmath, about 30 seconds.
from mpmath import mp, mpf, matrix, expm, exp, findroot
mp.dps = 60
def step(x, lam, g, w, t):
    M = matrix([[-lam, 0, w], [lam, -g, 0], [0, g, -w]])
    return expm(M*t, method='taylor')*x
def infected(J, c, w, a1, a2, T, L, eps):
    x = matrix([1, 0, 0]); g = c*w
    for lam, t in ((1, a1), (L, a2-a1), (eps, T-a2)): x = step(x, J*lam, g, w, mpf(t))
    return x[1]
def D(c, w, par):  # i(2)/i(1) - 2 : positive means more than twice as many
    return infected(2, c, w, *par)/infected(1, c, w, *par) - 2
w = mpf(1)
def best(c, Ts, a2len):
    out = None
    for T in Ts:
        for k in (mpf(1)/50, mpf(1)/10, mpf(1)/3, mpf(1)):
            for a1 in (mpf(1)/2, mpf(1)):
                a2 = a1 + a2len
                par = (a1, a2, a2+T, mpf(200), min(k*exp(-w*T), mpf(1)))
                d = D(c, w, par)
                if out is None or d > out[0]: out = (d, par)
    return out
for c in (mpf(4), mpf(3), mpf('2.5'), mpf('2.2'), mpf(2), mpf('1.5')):
    d, p = best(c, (1, 2, 4, 8, 16, 32), mpf(1)/20)
    print('c =', mp.nstr(c, 4), ' largest i(2J)/i(J) - 2 found:', mp.nstr(d, 5), ' at T =', mp.nstr(p[2], 4))
    if d > 0:
        f = lambda J: infected(J, c, w, *p)
        # scale the infectivity q so that q f(1) < 1 and q f(2) > 2, as in the proof
        q = 4/(f(2) + 2*f(1)); F = lambda J: q*f(J) - J
        grid = [mpf(j)/20 for j in range(1, 400)] + [mpf(20)*mpf('1.3')**j for j in range(0, 60)]
        v = [F(j) for j in grid]
        roots = [findroot(F, (a, b), solver='anderson', tol=mpf(10)**-40) for a, b, x, y in zip(grid, grid[1:], v, v[1:]) if x*y < 0]
        R0 = q*f(mpf(10)**-25)/mpf(10)**-25
        lo = F(mpf(10)**-12) > 0
        print('    q f(1) - 1 =', mp.nstr(q*f(1)-1, 4), ' q f(2) - 2 =', mp.nstr(q*f(2)-2, 4), ' R0 =', mp.nstr(R0, 6),
              ' roots J on the grid from 0.05:', [mp.nstr(r, 10) for r in roots], ' F>0 near 0:', lo)
