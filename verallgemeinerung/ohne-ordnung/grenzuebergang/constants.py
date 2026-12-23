"""Exact check of the numerical inequalities in BEWEIS.md (rational arithmetic, no rounding).

All quantities are upper bounds, unless the name says `lo`. Terms with a factor eps are evaluated at the
largest value allowed, eps = 1e-32 (kappa = 1e-16); they only get smaller for smaller kappa.
"""
from fractions import Fraction as Q
m, c = Q(399, 2000), Q(2847, 10**6)
kap = Q(1, 10**16); eps = kap**2; K = 1 / eps; F = K**2 / (2*m)
tlo, thi = Q(9, 10), Q(11, 10)
bad = 0
def ok(name, lhs, rhs):
    global bad
    good = lhs < rhs; bad += not good
    print(f"{'ok ' if good else 'BAD'} {name}: {float(lhs):.6g} < {float(rhs):.6g}")

print('# Section 3, values')
ulo, uhi, Plo, Phi = Q(75, 1000), Q(16, 10), Q(9, 10), Q(11, 10)
y, w, g, k = 20*eps, 15*eps, 50*eps, 60*eps
vlo, vhi = ulo - w, uhi + w
Vlo, Vhi = Plo*vlo - g, Phi*vhi + g; Uhi = Vhi + k
flo, fhi = Vlo, Vhi                                   # phi_j = V_{j-1}
ok('phi from below', Q(67, 1000), flo); ok('phi from above', fhi, Q(177, 100))
flo, fhi = Q(67, 1000), Q(177, 100)
p = (uhi + y) / flo; ok('p', p, 24); p = Q(24)
ok('0 < p', 0, ulo - y)
one_minus_u = 1 - ulo
# right-hand sides divided by K, for y also divided by phi
ok('y at +20 eps', 1 + (one_minus_u + (p*K*g + K*w)/flo)/K, F*y/K)
ok('y at -20 eps', (p - 1) + ((uhi - 1) + (p*K*g + K*w)/flo)/K, F*y/K)
ok('w', K*y, 2*K*w)
fP = c*1 + eps*(1 + Phi + Phi*vhi + Uhi); ok('Pv <= 2, so |1-Pv| <= 1', Phi*vhi, 2); ok('|f_P|', fP, Q(3, 1000)); fP = Q(3, 1000)
ok('g', vhi*fP + Phi*K*(y + w), K*g)
ok('k', K*g, K*k)

print('# Section 4, differences, in units of Delta; q >= eps, q <= q0')
q0 = kap + eps
Y, W, G, Z = 2000, 1100, 3700, 4000
dv = 1 + W*q0; ok('dv', dv, Q(1001, 1000)); dv = Q(1001, 1000)
dV = Phi*dv + vhi + G*q0; ok('dV, dphi', dV, Q(28, 10)); df = Q(28, 10)
dp = (1 + Y*q0 + p*df)/flo; ok('dp', dp, 1100); dp = Q(1100)
# y: all terms divided by K, right-hand side is the damping F phi Y q / K at q = eps
rhsy = F*fhi*y + K*fhi + p*K*g + K*w + fhi            # |right-hand side of y|, |phi-y-u| <= max(phi, y+u) <= fhi
part = [('phi-y-u', df + 1 + Y*q0), ('F y dphi', F*y*df/K), ('phi(1-u)', (fhi + df*1)/K),
        ('dtau', rhsy/K/tlo), ('slope', Y*kap/tlo/K)]
print('   parts', {a: float(b) for a, b in part})
# the terms K p g_ and K w grow with q: K p G q + K W q against F phi Y q
ok('y, terms proportional to q', p*G + W, F*flo*Y/K/1000)
ok('y', sum(b for _, b in part) + (K*g*dp)/K, F*flo*Y*eps/K*(1 - Q(1, 1000)))
rhsw = 2*K*w + K*y; ok('w', Y + rhsw/tlo + W*kap/tlo, 2*W)
dfP = c*(df + 0) + eps*(1 + 1 + df + df + 1); ok('d f_P', dfP, Q(9, 1000)); dfP = Q(9, 1000)
rhsg = K*g + vhi*fP + Phi*K*(y + w)
ok('g', Phi*(Y + W) + K*(y + w) + dv*fP + vhi*dfP + rhsg/tlo + G*kap/tlo, G)
rhsk = K*k + K*g; ok('k', G + rhsk/tlo + Z*kap/tlo, Z)

print('# Section 5, remainder; values in units of eps, differences in units of q Delta (eps <= q)')
z = m*p + Q(15, 2) + m*eps*uhi; ok('zeta - u', z, 13); ok('zeta - v', z + 0, 13)
dz = m*dp + Q(W, 2) + m*eps; ok('d(zeta - u), d(zeta - v)', dz, 800); dz = Q(800)
Dlo = Plo*(ulo - 13*eps); ok('P_ zeta_ from below', Q(67, 1000), Dlo); Dlo = Q(67, 1000)
N = 20 + 13 + p*(Phi*13 + 50); ok('N', N, 1580); N = Q(1580)
rz = m*N/Dlo + m*1; ok('rho^zeta', rz, 5000)
dD = Phi*(1 + 800*q0) + (uhi + 13*eps); ok('d(P_ zeta_)', dD, Q(28, 10)); dD = Q(28, 10)
dN = Y + dz + dp*(Phi*13 + 50) + p*(13 + Phi*dz + G)
drz = m*(dN/Dlo + N*dD/Dlo**2) + m*dv; ok('d rho^zeta', drz, 8*10**5)
rP = c*Phi*13 + (Phi - Plo) + (50 + 60)*eps; ok('rho^P', rP, 1)
drP = c*(13 + Phi*800) + 1 + (G + Z)*q0; ok('d rho^P', drP, 4)

print('# Section 6, assembly')
rho0 = Q(5, 10**8); tube = 5*rho0; Gam = 5; V, W1, A, th1 = Q(26, 10), Q(15, 10), 3600, Q(2, 10)
eX, eV, L = Q(1, 10**12), Q(1, 10**6), Q(52, 10)
E3 = Q(27182818284591, 10**13)
ok('exp(1.6) <= 5, i.e. e^8 <= 5^5', E3**8, 5**5)
zlo, zhi, Pl, Ph = Q(8, 100), Q(155, 100), Q(92, 100), Q(108, 100)
f = 1 + 2*tube                                       # exp(x) <= 1 + 2 x for the tiny exponents here
ok('u range below', ulo, zlo/f - 13*eps); ok('u range above', zhi*f + 13*eps, uhi)
ok('P range below', Plo, Pl/f); ok('P range above', Ph*f, Phi)
ez, eP = f/zlo, f/Pl
L2a = m*(ez*1 + ez*eP*Q(105, 100)**2); L2b = c*(eP*Q(5, 100)**2 + zhi*f)*20
ok('second derivative of h', max(L2a, L2b), 6); L2 = 6
ok('|Dh| in the tube', Q(51, 10) + L2*tube, L); ok('not an equilibrium', 2*rho0, Q(1, 1000))
r = max(ez*5000, eP*1*20)*eps; ok('|r|', r, 7*10**4*eps); r = 7*10**4*eps
Dl = 10                                              # Delta = 10 D
dzeta = zhi*f*5; ok('d zeta <= 7.8 D', dzeta, Q(78, 10)); ok('d u < 10 D', dzeta + 800*q0*Dl, Dl)
ok('d P < 10 D', Ph*f*Q(5, 100)*5, Dl)
dra = ez*8*10**5*Dl + ez*5*5000; drb = 20*(eP*4*Dl + eP*Q(5, 100)*5*1)
ok('d r', max(dra, drb), 11*10**7); dr = 11*10**7
ok('ln zeta - ln u', 13/ulo*Q(101, 100), 180)
ok('d(ln zeta - ln u)', (800/ulo + 13/ulo**2)*Dl*Q(101, 100), 14*10**4); s, ds = 180*eps, 14*10**4
ok('start inside the tube', rho0 + s, tube)
taud = rho0 + Q(1, 10**4); thi2 = 1 + Q(1, 1000)     # tau in 1 +- 0.001
b3a = rho0*L*tube + thi2*Q(1, 2)*L2*tube**2 + thi2*r + eX + (eV + L*eX)*rho0
ok('one solution, source term', b3a, Q(14, 10**13)); b3a = Q(14, 10**13)
e1 = Gam*(s + b3a); ok('one solution, tube', (V + W1)*rho0 + e1 + s, tube)
ok('one solution, back into the ball', th1*rho0 + A*(e1 + s + eX), rho0)
b3b = rho0*L*5 + thi2*L2*tube*5 + L*tube + eV + L*eX + thi2*dr*kap + r
ok('two solutions, source term', b3b, Q(12, 10**6)); b3b = Q(12, 10**6)
e2 = Gam*(ds*q0 + b3b); ok('two solutions, |dX| < 5 D', V + W1 + e2 + ds*q0, 5)
ok('contraction, slow part', th1 + A*(e2 + ds*eps), Q(5, 10))
ok('contraction, fast part', kap*Dl, Q(5, 10))
print('all inequalities hold' if not bad else f'{bad} FAILED'); raise SystemExit(bad > 0)
