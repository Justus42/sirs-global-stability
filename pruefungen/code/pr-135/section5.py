"""Section 5 of the theorem (from the limit wave to the network with eps = 10^-20), all inequalities recomputed in ball arithmetic.
Written from the formulas derived by hand in the report, called by wave_interval.py with its own constants."""
from flint import acb, arb, fmpq

m, c = fmpq(399, 10), fmpq(5694, 10000)
hi = lambda x: arb(x.upper())
lo = lambda x: arb(x.lower())


def big(*xs):
    b = xs[0]
    for x in xs[1:]: b = b if b >= x else x
    return b


def rng(t, extra, n=1 << 16):
    """enclosure [min, max] of a real trigonometric polynomial t, widened by extra: grid values and |t'| <= sum 2 pi |k c_k|"""
    H = t.H
    co = t.c()
    assert n > 2*H
    z = [acb(0)]*n
    for i, x in enumerate(co): z[(i-H) % n] = x
    val = [x.real for x in acb.dft(z)]                # t(-j/n), Arb's rigorous discrete Fourier transform
    slope = 2*sum((abs(z)*2*arb.pi()*k for k, z in enumerate(co[H+1:], 1)), arb(0))
    mx, mn = val[0].upper(), val[0].lower()
    for x in val[1:]:
        if x.upper() > mx: mx = x.upper()
        if x.lower() < mn: mn = x.lower()
    e = slope/(2*n)+extra
    return lo(arb(mn)-e), hi(arb(mx)+e)


def chain(eps, c1, c2, L, l1, l2, log):
    """steps 1 and 2: bounds of the defects rho1, rho2, theta, theta' for every input phi with c1 <= phi <= c2, |phi'| <= L, l1 <= period <= l2"""
    F = 1/(2*m*eps**2); B = F-1; A = 1/eps; k = 1-2*m*eps**2
    mu = (A+F*c2)*(1+eps)/B                              # mean of u and v
    V = ((1+k)*mu+2*m*eps*(1+eps)+l2*2*m*(1+eps))/k
    for _ in range(4):
        p = (A+1+B*V)/(A+F*c1)
        dz = 2*m/(1+k)*(1+p+eps*(1+V))
        U = eps*(2*m*p+dz)/(1+k)                         # |u - zeta|
        X = k*U+2*m*eps*p                                # |v - zeta|
        y = (L*p+k*(U+X)/eps)/(F*c1+A)
        De = y+U+X+2*m*eps**2*(1+V)+2*m*eps*(1+p)        # |p phi - v|
        s = 2/(1+k)-1
        r1 = m*((X+De)/c1+eps*(1+V)+s*(1+p+eps*(1+V)))
        zlo, zhi = c1*(1-r1/m), c2*(1+r1/m)
        V = big(zhi+X, zhi+U)
    psi = zlo-X
    den = eps**2+(c+eps)*psi-eps*V
    assert psi > 0 and den > 0 and r1 < m
    p2 = (eps**2+c)/den
    q2 = (eps**2+c)/(eps**2+(c+eps)*V)
    dp2 = eps**2+c+eps*V*p2+(eps**2+(c+eps)*V)*p2
    E = eps*(dp2*V+p2*De/eps)
    r2 = eps**2*(1+p2)+2*eps*V*p2+c*p2*X
    E2, g = E+p2*X, q2*zlo
    assert E2 < g
    th = E2/(g-E2)
    dth = (E/eps)/(g-E2)+dp2/q2+dz/zlo
    if log: print('  v <= %s, p <= %s, |rho1| <= %s, |rho2| <= %s, |theta| <= %s, |theta\'| <= %s' % tuple(hi(x).str(4, radius=False) for x in (V, p, r1, r2, th, dth)))
    return r1, r2, th, dth


def run(lam, avP, Q, RA, w, Y, Zof, K):
    w = [arb(float(t)) for t in w]; D = 2*K+1
    ones = [sum((x*x for x in col), arb(0)) for col in
            ([sum((w[b]*arb(float(RA[b, 1+q*D+j])) for b in range(4)), arb(0)) for j in range(D)] for q in range(3))]
    C = [(ones[q]+2*(w[1+q]/(2*arb.pi()))**2/K).sqrt() for q in range(3)]           # L^2 -> weighted l^1
    na, nv, nP = [t.norm() for t in avP]
    R0 = arb('2e-7')                                                                # ranges are valid for every R <= R0
    jobs = [(t, R0/w[1+i]) for i, t in enumerate(avP)]+[(Q, na*R0/w[3]+nP*R0/w[1]+R0*R0/(w[1]*w[3]))]
    (am, aM), (vm, vM), (Pm, PM), (Qm, QM) = [rng(*j) for j in jobs]
    print('constants C_a, C_v, C_P: %s; ranges a [%s, %s], v [%s, %s], P [%s, %s], S(Pa) [%s, %s]' %
          (', '.join(x.str(4, radius=False) for x in C), *[x.str(5, radius=False) for x in (am, aM, vm, vM, Pm, PM, Qm, QM)]))
    assert am > 0 and vm > 0 and Pm > 0 and Qm > 0
    c1, c2, l1, l2 = arb('0.999')/QM, arb('1.001')/Qm, arb('0.99'), arb('1.01')
    Ls = arb(10)**9                                                                 # Lipschitz constant in scaled time

    def works(eps, R, log=False):
        r1, r2, th, dth = chain(eps, c1, c2, Ls/l1, l1, l2, log)
        t = th.exp()-1
        lm = abs(lam)+R/w[0]
        ga, gv, gP = m*aM*QM*t+aM**2*r1, m*QM*vM*t+r1, PM**2*r2                      # forcing without the factor lambda
        S = lm*(C[0]*ga+C[1]*gv+C[2]*gP)
        dQ = PM/w[1]+aM/w[3]
        La = ga/w[0]+lm*(m*t*(QM/w[1]+aM*dQ)+2*aM*r1/w[1])
        Lv = gv/w[0]+lm*m*t*(QM/w[2]+vM*dQ)
        LP = gP/w[0]+lm*2*PM*r2/w[3]
        Lip = C[0]*La+C[1]*Lv+C[2]*LP
        q = Zof(float(R))+Lip
        dphi = c2*(lm*(c*(vM+PM)+PM*r2+m*(QM*(1+t)+aM)+aM*r1)+l2*dth)
        tests = [('self map: Y + forcing + contraction*R < R', Y+S+q*R, R), ('contraction < 1', q, arb(1)), ('|period - 1| < 0.01', abs(lam-1)+R/w[0], arb('0.01')),
                 ('c1 < phi', c1, (-th).exp()/QM), ('phi < c2', th.exp()/Qm, c2), ('|phi\'| (scaled time) < 10^9', dphi, Ls)]
        if log:
            for n, x, y in tests: print('  %-45s %12s < %-12s %s' % (n, hi(x).str(5, radius=False), lo(y).str(5, radius=False), 'ok' if x < y else 'FAILS'))
        return all(bool(x < y) for n, x, y in tests)
    for s in ('1e-20', '1e-19', '1e-18'):
        Rs = [r for r in ('2e-9', '5e-9', '1e-8', '2e-8', '5e-8', '1e-7', '2e-7') if works(arb(s), arb(r))]
        print('eps = %s: chain of section 5 %s' % (s, 'HOLDS, radii '+', '.join(Rs) if Rs else 'fails for all radii tried'), flush=True)
        works(arb(s), arb(Rs[0] if Rs else '1e-7'), True)
