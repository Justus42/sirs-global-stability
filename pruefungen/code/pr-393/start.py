"""Susceptible fraction at time 0 with the past of the wave: fixed protection against the two exponential stages."""
from mpmath import mp, mpf, quad, findroot, ellipf, ellipe, ellipk, ellipfun, sin, cos, sqrt, pi, exp, linspace
mp.dps = 25
phi = pi / 3
def par(m):
    s, c = sin(phi), cos(phi); d = sqrt(1 - m*s*s); b = ellipf(phi, m)
    return s, c, d, b, b*(1 - m*s**4)/(2*s*c*d)
gap = lambda m: (lambda s, c, d, b, a: a - a*a + b*(b - ellipe(phi, m)))(*par(m))
m = findroot(gap, (mpf('0.5632'), mpf(7)/12), solver='anderson')
s, c, d, b, a = par(m); K = ellipk(m); p = 2*K/b; r = p - 1
sn = ellipfun('sn')
U = lambda t: a - b*m*s*sn(b*(t - .5), m=m)*sn(b*(t + .5), m=m)
R = p*a*a - 2*b*(K - ellipe(m))
still = lambda x: (1 + 2*x/r)*exp(-2*x/r)
print('m', m, 'r', r, 'R0', R, 'protection over before time 1:', 1 - still(1))
def start(t0):
    J = lambda u: U(t0 + u)*U(t0 + u - 1)/R
    g = linspace(-r, 0, 9)
    return U(t0)/R, 1 - quad(J, g), 1 - quad(lambda u: still(-u)*J(u), g), U(t0-1), R*quad(J, [-1, 0])
for name, t0 in (('peak of S', 0), ('S at 40 %, rising', None), ('S at 40 %, falling', None), ('lowest S', p/2)):
    if t0 is None: t0 = findroot(lambda t: U(t)/R - mpf('0.40'), -.3 if 'rising' in name else .3)
    print(name, 't0=%s' % mp.nstr(t0, 5), [mp.nstr(v, 7) for v in start(t0)], '= S fixed (formula, integral), S two stages, F(0) (formula, integral)')
vals = [(start(t)[0], start(t)[2]) for t in linspace(0, p, 25)]
print('over all starting times: two stages', mp.nstr(min(v[1] for v in vals), 5), '..', mp.nstr(max(v[1] for v in vals), 5))
