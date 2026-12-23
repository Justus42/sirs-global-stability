"""Exact check (rational arithmetic) of the identities in DOPPELT.md, written independently of the author's scripts.
Every quantity is a + sum b_i * L_i with rational a, b_i, where L_i are logarithms treated as independent unknowns.
Both sides are evaluated at random rational parameters; agreement at all points means the rational functions agree."""
from fractions import Fraction as Q
import random
random.seed(121)
rnd = lambda lo=1, hi=60: Q(random.randint(lo, hi), random.randint(1, 40))

class L(dict):                                   # linear form in 1 and the logarithms
    def __add__(s, o):
        o = o if isinstance(o, L) else L({1: Q(o)}); r = L(s)
        for k_, v_ in o.items(): r[k_] = r.get(k_, Q(0)) + v_
        return r
    __radd__ = __add__
    def __mul__(s, c): return L({k_: v_*c for k_, v_ in s.items()})
    __rmul__ = __mul__
    def __neg__(s): return s*Q(-1)
    def __sub__(s, o): return s + (-o if isinstance(o, L) else -Q(o))
    def __rsub__(s, o): return -s + o
    def zero(s): return all(v_ == 0 for v_ in s.values())
def h(v, logv): return logv*Q(-1) + (v - 1)

def city():
    """gamma, delta, nu, tau, q1, k, x* free; z* from the x-equation, y* from the z-equation"""
    while True:
        ga, de, nu, tau, q1, X = (rnd() for _ in range(6)); k = 1 + Q(random.randint(1, 40), 40)
        if random.random() < .2: nu = Q(0)
        r, e = q1 + ga*tau, q1 + de/tau; a = k*q1 + tau*nu; mS, mI, mR = a - nu, r - ga, e - de
        # mS - aX + de Z = r (e Z - nu X)/ga
        Z = (mS - a*X + r*nu*X/ga)/(r*e/ga - de); Y = (e*Z - nu*X)/ga
        if min(mS, mI, mR, Z, Y) > 0: return ga, de, nu, tau, q1, X, k, r, e, a, mS, mI, mR, Z, Y

n = {}
def check(name, ok): n.setdefault(name, []).append(bool(ok))

for _ in range(1500):
    ga, de, nu, tau, q1, X, k, r, e, a, mS, mI, mR, Z, Y0 = city()
    q2 = e + ga*tau; Js = r*Y0; D = de*Z; Ps = X + Y0 + tau*Z
    check('tau solves the quadratic', ga*tau**2 - (r - e)*tau - de == 0)
    check('q1 = muI + gamma(1-tau) = muR + delta(1-1/tau); q1+q2, q1 q2', q1 == mI + ga*(1 - tau) == mR + de*(1 - 1/tau) and q1 + q2 == r + e and q1*q2 == r*e - ga*de)
    check('(K) <=> k <= 1 (the two differences are equal)', (ga - nu + mI - mS) - (ga - nu)*tau == q1 - (a - tau*nu))
    check('sign of tau-1 is the sign of muI-muR', (tau >= 1) == (mR <= mI))
    T = q2*Z/ga; g = (1 - nu/ga)*X/T; gx = X/T; ka = (k - 1)*gx; Y = 1 + g; y0 = Y - gx; al = k*gx/(y0 + k*gx)
    eps, th = q1/q2, q1*q2/(ga*de)
    check('Y = P*/T, y0 = 1-(nu/gamma)g_x in (0,1]', Y == Ps/T and y0 == 1 - nu/ga*gx and 0 < y0 <= 1)
    check('muS/q1 = T(Y+kappa); lower end is -(1-1/k)y0', mS/q1 == T*(Y + ka) and mS/(k*q1*T) - Y == -(1 - 1/k)*y0)
    check('theta >= 4 eps/(1-eps)^2', th >= 4*eps/(1 - eps)**2)
    check('a x*/D as in (4)', a*X/D == gx - g + k*th*gx + nu*r*tau*gx/(ga*de))
    # state: p, u/M =: s rational, omega in the open range (3), y > 0
    w = -(1 - 1/k)*y0 + (ka + (1 - 1/k)*y0)*Q(random.randint(1, 99), 100); N = Y + w; M = 1 + w
    p = N/gx*Q(random.randint(1, 99), 100); u = M*rnd(); x, z = p*X, u*Z; P = N*T; y = P - x - tau*z; J = rnd()   # J: incidence, arbitrary; y may be negative, the identity does not care
    Lp, Ls = L({'p': Q(1)}), L({'s': Q(1)}); s = u/M
    dx, dy, dz = mS - a*x + de*z - J, J - r*y, ga*y + nu*x - e*z; dw = (dx + dy + tau*dz)/T; du = dz/Z
    m = N - g*p; Qq = w + ka*(p - 1)
    check('omega and u equations (1)', dw == -q1*Qq and du == -q2*(u - m))
    G = max(g, Q(0)); H = h(s, Ls)
    Psi_u = M*M/(M + G)*(1 - 1/s)/M; Psi_w = H*((M*M + 2*M*G)/(M + G)**2) - M*M/(M + G)*(1 - 1/s)*u/M**2
    loss = Js*Lp + J*(1/p - 1) - (1 - 1/p)*dx - D/q1*al*w*dw/ka - D/q2*(Psi_u*du + Psi_w*dw)
    def rhs4(eps, th, axD, g=g, gx=gx, w=w, u=u, G=G):
        Y = 1 + g; ka = (k - 1)*gx; y0 = Y - gx; al = k*gx/(y0 + k*gx); M = 1 + w; m = M + g - g*p; Qq = w + ka*(p - 1)
        Pu = M/(M + G)*(1 - M/u); Pw = H*((M*M + 2*M*G)/(M + G)**2) - (u - M)/(M + G)
        return (1 + th*(Y + ka))*h(1/p, -Lp) + axD*h(p, Lp) - (u - 1)*(1 - 1/p) + al*w/ka*Qq + Pu*(u - m) + eps*Qq*Pw
    check('(4) = loss computed from the model', (loss*(1/D) - rhs4(eps, th, a*X/D)).zero())
    check('control: 1 % error in D noticed', not (loss*(1/D) - rhs4(eps*Q(101, 100), th, a*X/D)).zero())
    if g < 0:                                    # section 3 (a)
        s_ = -g; b = u/(M*p); new = rhs4(eps, th, gx/Y*(1 + k*th), g=Q(0), gx=gx/Y, w=w/Y, u=s*(1 + w/Y), G=Q(0))
        check('3(a): reduction to g = 0', (rhs4(eps, th, gx - g + k*th*gx) - new*Y - s_*(b + 1/b - 2)).zero() and M >= s_ + gx*p)
        check('3(a): new city in range (3)', -(1 - 1/k)*y0/Y <= w/Y <= ka/Y and gx/Y*p <= N/Y)
    else:                                        # (6), (7) with q rational
        q = rnd(); p = q*q; el = rnd(); u = M*q*el; Lq, Ll = L({'q': Q(1)}), L({'l': Q(1)}); Lp = 2*Lq; H = h(q*el, Lq + Ll)
        xi, K = g/N, M/N; m = N - g*p; rh = m/q; cc = 1 + xi - xi*q; ct = k/((k - 1)*(y0 + k*gx)); Qq = w + ka*(p - 1)
        F = 2*h(1/q, -Lq) + 2*w*(1/q - 1) + M*xi*(q - 1)**2 + (gx - g)*h(p, Lp) + al*w*(p - 1) + ct*w*w
        B0 = xi*(q - 1) - (1 + xi)*Lq
        f7 = F + th*((Y + ka)*h(1/p, -Lp) + k*gx*h(p, Lp)) + K*(rh*(el + 1/el - 2) + eps*Qq*(B0 + xi*q*(el - 1 - Ll) - cc*Ll))
        check('(6),(7)', (rhs4(eps, th, gx - g + k*th*gx, u=u, w=w) - f7).zero())
        check('control for (7) noticed', not (rhs4(eps, th, gx - g + k*th*gx, u=u, w=w) - f7 - w*w/50).zero() or w == 0)
# the corollary: rates drawn without using (Z); tau rational because r - e = gamma tau - delta/tau is prescribed
hit = without = 0
for _ in range(60000):
    ga, de, tau, mI = Q(random.randint(1, 40), 10), Q(random.randint(1, 40), 10), Q(random.randint(1, 40), 13), Q(random.randint(1, 40), 10)
    mR = mI + ga - de - ga*tau + de/tau; nu = Q(random.randint(0, 200), 10)
    if mR <= 0: continue
    mS = 2*min(mI, mR)*random.choice([1, Q(random.randint(1, 100), 100)]); q1 = mI + ga*(1 - tau); Zok = mS + nu - tau*nu <= 2*q1
    if nu <= 2*ga or mR <= mI: hit += 1; check('corollary: simple version implies (Z)', Zok)
    else: without += not Zok
print('cities with mu_S <= 2 min(mu_I, mu_R) but nu > 2 gamma and mu_R > mu_I that violate (Z):', without)
# explicit example: gamma = delta = 1, nu = 0, mu_I = mu_R = 1/100, mu_S = 1/50, x* = 1/5 (one city, g(y) = y)
mS, mI, ga, de, X = Q(1, 50), Q(1, 100), Q(1), Q(1), Q(1, 5); r = e = ga + mI; q1 = mI; Y_ = mS*(1 - X)/(r - ga*de/e); Z_ = ga*Y_/e
print('example: tau = 1, (a - tau nu)/q1 =', mS/q1, '; W =', r/X, '; (B) means delta z* < 2 muS x*:', de*Z_ < 2*mS*X, float(de*Z_), float(2*mS*X))
print('identity / fact: random rational points, all true?')
for nm, v in n.items(): print(f'{nm:66s} {len(v):5d}  {all(v)}')
