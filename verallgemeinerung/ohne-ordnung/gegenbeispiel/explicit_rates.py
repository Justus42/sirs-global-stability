"""Explicit rates: checks the chain of inequalities of SATZ.md, section 5, for one given eps, with 60-digit arithmetic.
Input: the constants written by limit_proof.py. Derivatives (names ending in 1) are with respect to true time.
usage: explicit_rates.py results/constants_K700.json 1e-20"""
import json
import sys
from mpmath import mp, mpf, log, exp

mp.dps = 60
con = json.load(open(sys.argv[1]))
eps = mpf(sys.argv[2])
frac = lambda s: mpf(s.split('/')[0])/mpf(s.split('/')[1])
m, c = frac(con['m0']), frac(con['c0'])
(amin, amax), (vmin, vmax), (Pmin, Pmax), (Qmin, Qmax) = ([mpf(x) for x in con[k]] for k in ('a', 'v', 'P', 'Pa'))
C = [mpf(con['C_'+k]) for k in 'avP']
R, Z, Y = mpf(con['R']), mpf(con['Z']), mpf(con['Y'])
ok = True


def check(text, small, large):
    global ok
    good = small < large
    ok &= good
    print('%-62s %12s < %-12s %s' % (text, mp.nstr(small, 5), mp.nstr(large, 5), 'ok' if good else 'FAILS'))


# the set of inputs: c1 <= phi <= c2, |dphi/dt| <= L, .99 <= period <= 1.01
c1, c2, L, lmin, lmax = mpf('.999')/Qmax, mpf('1.001')/Qmin, mpf(10)**9, mpf('.99'), mpf('1.01')

# city M: A = r = e = 1/eps, F = 1/(2 m eps^2), B = F-1
A, F = 1/eps, 1/(2*m*eps**2)
B, k = F-1, 1-2*m*eps**2
V = ((1+k)*(A+F*c2)*(1+eps)/B + 2*m*eps*(1+eps) + 2*m*lmax*(1+eps))/k           # first bound for v and u
for _ in range(3):
    p = (A+1+B*V)/(A+F*c1)
    zeta1 = 2*m*(1+p+eps*(1+V))/(1+k)
    W = eps*(2*m*p+zeta1)/(1+k)                                              # |u - zeta|
    X = W+2*m*eps*p                                                         # |v - zeta|
    y = (L/lmin*p+(W+X)/eps)/(F*c1)
    d = y+W+X+2*m*eps**2*(1+V)+2*m*eps*(1+p)                                # |p phi - v|
    v1 = d/eps
    rho1 = m*((X+d)/c1+eps*(1+V)) + 2*m*m*eps**2*(1+p+eps*(1+V))
    assert rho1 < m
    zmin, zmax = c1*(1-rho1/m), c2*(1+rho1/m)
    V = zmax+X+W
psi = zmin-X
assert psi > 0

# city C: A = eps^2, F = c+eps, B = eps, r = 1/eps, e = 1
den = eps**2+(c+eps)*psi-eps*V
assert den > 0
p2 = (eps**2+c)/den
p2min = (eps**2+c)/(eps**2+(c+eps)*V)
V2 = p2*V
p21 = eps**2+c+eps*V2+(eps**2+(c+eps)*V)*p2
E = eps*(p21*V+p2*v1)
rho2 = eps**2*(1+p2)+2*eps*V2+c*p2*X
E2, g = E+p2*X, p2min*zmin
assert E2 < g
theta = E2/(g-E2)
theta1 = (E/eps)/(g-E2)+p21/p2min+zeta1/zmin
print('eps', mp.nstr(eps, 5), ' bounds: v', mp.nstr(V, 5), ' p', mp.nstr(p, 5), ' p2', mp.nstr(p2, 5), ' rho1', mp.nstr(rho1, 4),
      ' rho2', mp.nstr(rho2, 4), ' theta', mp.nstr(theta, 4))

# forced limit equations: forcing (g_a, g_v, g_P), sup norms, and its Lipschitz constant on the ball
t = exp(theta)-1
ga = lmax*(m*amax*Qmax*t+amax**2*rho1)
gv = lmax*(m*Qmax*vmax*t+rho1)
gP = lmax*Pmax**2*rho2
S = C[0]*ga+C[1]*gv+C[2]*gP
big = 10*(1+amax+vmax+Pmax+Qmax)
lip = (C[0]+C[1]+C[2])*m*big**3*(t+rho1+rho2)                                  # generous: every weight is >= .3
check('ball is mapped into itself: Y + forcing + (Z+lip) R', Y+S+(Z+lip)*R, R)
check('contraction', Z+lip, 1)
check('period stays in the set', abs(mpf(con['lam'])-1)+R, mpf('.01'))
check('phi stays above c1', c1, exp(-theta)/Qmax)
check('phi stays below c2', exp(theta)/Qmin, c2)
check('Lipschitz bound of phi (scaled time)', c2*(lmax*(c*(Pmax+vmax)+rho2*Pmax+m*(amax+exp(theta)*Qmax)+rho1*amax)+lmax*theta1), L)
print('ALL CHECKS PASSED' if ok else 'NOT PROVED')
sys.exit(not ok)
