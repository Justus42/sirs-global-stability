"""Own numbers for the review of PR 395: bound, sharp distribution, gamma sine mean, wave bound (mpmath, no proof)."""
from mpmath import mp, mpf, quad, sin, cos, pi, sqrt, exp, gamma, tan, inf, linspace, nstr
mp.dps = 20
print('bound', sqrt(pi**2/8 - 1))
d = lambda x: pi*(1 - x)*sin(pi*x)
m0, m1, m2 = (quad(lambda x: d(x)*x**n, [0, 1]) for n in range(3))
print('sharp: mass', m0, 'variation', sqrt(m2 - m1**2)/m1)
print('sharp: smallest sine mean for w = 0.25 .. 60:', nstr(min(quad(lambda x: d(x)*sin(w*x), linspace(0, 1, 12)) for w in (mpf(j)/4 for j in range(1, 241))), 5))
for k in (mpf('2.2'), mpf(3), mpf(5)):
    dens = lambda x: x**(k-1)*exp(-x)/gamma(k)
    best = None
    for j in range(1, 60):
        phi = pi/2*j/60
        if not pi < k*phi < 2*pi: continue
        w = tan(phi); s, c = cos(phi)**k*sin(k*phi), cos(phi)**k*cos(k*phi)
        b = 1 + 2*w*k*(-s)/(s*s + (1 - c)**2)
        if best is None or b > best[0]: best = (b, w, s, c)
    b, w, s, c = best
    print('gamma', k, 'variation', nstr(1/sqrt(k), 5), 'w', nstr(w, 5), 'sine mean', nstr(s, 6), '=', nstr(quad(lambda x: dens(x)*sin(w*x), linspace(0, 60, 121)), 6), 'largest wave bound', nstr(b, 6), 'period/mean', nstr(2*pi/w/k, 5))
print('fixed time 1, w = 3 pi/2: bound', 1 + 3*pi/2, 'period', mpf(4)/3)
