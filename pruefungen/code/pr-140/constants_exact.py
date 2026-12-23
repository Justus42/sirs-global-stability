"""Own exact check (fractions) of every inequality used in sections 3 to 7 of BEWEIS.md.

Written from my own derivation, not from constants.py. `steps(kappa, **changes)` returns (name, left, right)
with left < right required. Run for several kappa, and with changed constants as a control."""
from fractions import Fraction as Q
m, c = Q(399, 2000), Q(2847, 10**6)

def steps(kap, By=2000, Bw=1100, Bg=3700, Bk=4000, y=20, w=15, g=50, k=60, rho=Q(5, 10**8), nA=3000,
          defect=Q(1, 10**12), defV=Q(1, 10**6), fac=Q(4, 10)):
    e = kap**2; K = 1/e; F = K*K/(2*m); L = []
    add = lambda name, a, b: L.append((name, Q(a), Q(b)))
    ulo, uhi, Pl, Ph, tl = Q(75, 1000), Q(8, 5), Q(9, 10), Q(11, 10), Q(9, 10)
    fl, fh = Q(67, 1000), Q(177, 100)
    # Lemma 2. y, w, g, k are the bounds divided by eps
    add('L2 phi low', fl, Pl*(ulo - w*e) - g*e); add('L2 phi high', Ph*(uhi + w*e) + g*e, fh)
    add('L2 p', (uhi + y*e)/fl, 24); p = Q(24); add('L2 p > 0', y*e, ulo)
    rest = fh*(1 - ulo) + p*g + w                      # phi(1-u), K p g, K w
    rest2 = fh*(uhi - 1) + p*g + w
    add('L2 y up', K*fl*1 + rest, F*fl*y*e)            # smallest phi is worst: K phi against 50 K phi
    add('L2 y down', K*fl*(p - 1) + rest2, F*fl*y*e)
    add('L2 w', K*y*e, 2*K*w*e)
    fP = c + e*(1 + Ph + Ph*(uhi + w*e) + fh + k*e); add('L2 Pv', Ph*(uhi + w*e), 2)
    vh = uhi + w*e
    add('L2 g', vh*fP + Ph*(y + w), g); add('L2 k', g, k)
    # Lemma 3, units of Delta. Terms const + coefficient*(K q), K q >= 1; q <= q0
    q0 = kap + e
    dv = 1 + Bw*q0; dPv = Ph*dv + vh; dV = dPv + Bg*q0
    add('L3 dv', dv, Q(1001, 1000)); add('L3 dV', dV, Q(14, 5)); dph = Q(14, 5)
    dp = (1 + By*q0 + p*dph)/fl; add('L3 dp', dp, 1100); dp = Q(1100)
    # y equation: damping F phi By q; compare coefficients divided by K
    H2 = F*fh*y*e + K*max(fh, uhi + y*e - fl) + rest
    const = K*(dph + 1) + F*y*e*dph + fh + (1 - ulo)*dph + K*g*e*dp + H2/tl + By*kap/tl
    lin = By + p*Bg + Bw                               # K dy, K p dg, K dw, each times K q
    add('L3 y', const + lin, F*fl*By*e)
    add('L3 w', By + (2*w + y)/tl + Bw*kap/tl, 2*Bw)
    dfP = c*dPv + e*(1 + dPv + dV + Bk*q0)
    add('L3 g', Ph*(By + Bw) + (y + w) + dv*fP + vh*dfP + (g + vh*fP + Ph*(y + w))/tl + Bg*kap/tl, Bg)
    add('L3 k', Bg + (k + g)/tl + Bk*kap/tl, Bk)
    # Lemma 4. values / eps, differences / (q Delta), eps <= q
    z = m*p + Q(w, 2) + m*e*uhi; add('L4 zeta-u, zeta-v', z, 13); z = Q(13)
    dz = m*dp + Q(Bw, 2) + m*e; add('L4 d(zeta-u), d(zeta-v)', dz, 800); dz = Q(800)
    add('L4 D0', fl, Pl*(ulo - z*e))
    N = y + z + p*(Ph*z + g); rz = m*N/fl + m*max(1, vh - 1); add('L4 rho zeta', rz, 5000)
    dN = By + dz + dp*(Ph*z + g) + p*(Ph*dz + z + Bg); dD = Ph*(1 + dz*q0) + uhi + z*e
    drz = m*(dN/fl + N*dD/fl**2) + m*dv; add('L4 d rho zeta', drz, 8*10**5)
    add('L4 rho P', c*Ph*z + Q(1, 10) + (g + k)*e, 1)
    add('L4 d rho P', c*(Ph*dz + z) + 1 + (Bg + Bk)*q0, 4)
    # Section 6/7. exp(t) <= 1 + 2t for 0 <= t <= 1
    tube = 5*rho; ex = 1 + 2*tube
    zl, zh, pl, ph = Q(8, 100)/ex, Q(155, 100)*ex, Q(92, 100)/ex, Q(108, 100)*ex
    add('7.1 u low', ulo, zl - 13*e); add('7.1 u high', zh + 13*e, uhi); add('7.1 P low', Pl, pl); add('7.1 P high', ph, Ph)
    add('7.2 a', m*(1/zl + Q(21, 20)**2/(zl*pl)), 6); add('7.2 b', 20*c*(1/pl/400 + zh), 6)
    add('7.2 Dh', Q(51, 10) + 6*tube, Q(52, 10)); Dh = Q(52, 10)
    R = max(5000/zl, 20/pl)*e; add('r', R, 7*10**4*e); R = 7*10**4*e
    s = Q(13)/(ulo*(1 - 13*e/ulo)); add('ln zeta - ln u', s, 180); s = 180*e   # |ln(1+x)| <= |x|/(1-|x|)
    add('(27183/10000)^8 < 5^5', Q(27183, 10000)**8, 5**5)
    tb, t1 = 1 + Q(1, 10**4), 1 + Q(1, 10**4) + rho
    b1 = tb*3*tube**2 + rho*Dh*tube + t1*R + defect + (defV + Dh*defect)*rho
    e1 = 5*(s + b1); add('step 1 tube', (Q(26, 10) + Q(3, 2))*rho + e1 + s, tube)
    add('step 1 start in tube', rho + s, tube)
    add('step 1 ball', rho/5 + nA*(e1 + s + defect), rho)
    dr = max(8*10**5*10/zl + 5*5000/zl, 20*(40/pl + Q(1, 4)/pl))
    d0 = (Q(800)*10/ulo + 13*10/ulo**2)/(1 - 13*e/ulo)
    b2 = rho*Dh*5 + t1*6*tube*5 + Dh*tube + t1*dr*(kap/2 + e) + R + defV + Dh*defect
    e2 = 5*(d0*q0 + b2)
    add('step 2 start', 1 + d0*q0, 5); add('step 2 dX', Q(26, 10) + Q(3, 2) + e2, 5)
    add('step 2 du', zh*(Q(41, 10) + e2) + 800*q0*10, 10); add('step 2 dP', ph/4, 10)
    add('step 2 slow', Q(1, 5) + nA*(e2 + d0*e), fac); add('step 2 fast', 10*kap, fac)
    add('not an equilibrium', 2*rho, Q(1, 1000))
    return L

if __name__ == '__main__':
    L = steps(Q(1, 10**16)); print('kappa = 1e-16')
    for a, b, d in L: print(f"  {'ok ' if b < d else 'BAD'} {a}: {float(b):.7g} < {float(d):.7g}  (slack {float(1 - b/d):.1%})")
    for k in (17, 20, 40, 100): print(f'kappa = 1e-{k}: failures', [a for a, b, d in steps(Q(1, 10**k)) if not b < d])
    print('how large may kappa be?', {f'1e-{k}': [a for a, b, d in steps(Q(1, 10**k)) if not b < d] for k in (15, 14, 13, 12, 11, 10, 9, 8)})
    new = dict(nA=3600, fac=Q(1, 2))
    print('revised version (commit dba96ec): |A| <= 3600, factor 0.5')
    for k in (16, 17, 20, 40, 100): print(f'  kappa = 1e-{k}: failures', [a for a, b, d in steps(Q(1, 10**k), **new) if not b < d])
    for a, b, d in steps(Q(1, 10**16), **new):
        if a in ('step 1 ball', 'step 2 slow', 'step 2 fast', '7.2 Dh', 'step 1 start in tube', 'not an equilibrium'): print(f'  {a}: {float(b):.7g} < {float(d):.7g}')
    print('  control, |A| <= 5500 must fail:', [a for a, b, d in steps(Q(1, 10**16), nA=5500, fac=Q(1, 2)) if not b < d])
    print('controls (each must fail):')
    for ch in (dict(y=8), dict(w=9), dict(g=38), dict(Bk=3800), dict(Bg=3500), dict(Bw=1020), dict(By=1400),
               dict(rho=Q(2, 10**7)), dict(nA=7000), dict(defect=Q(3, 10**12)), dict(defV=Q(1, 10**5))):
        print('  ', {a: float(b) for a, b in ch.items()}, '->', [a for a, b, d in steps(Q(1, 10**16), **ch) if not b < d])
