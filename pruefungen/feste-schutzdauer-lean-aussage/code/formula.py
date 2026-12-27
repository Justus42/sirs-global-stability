"""Checks of the wave formula with 40 digits (mpmath). Own code, written from the formulas in BEWEIS.md."""
from mpmath import mp, mpf, sqrt, sin, cos, pi, quad, findroot, ellipk, ellipf, ellipfun, linspace, diff
mp.dps = 40

def data(phi, m):
    s, c = sin(phi), cos(phi); d = sqrt(1 - m*s*s); b = ellipf(phi, m)
    E = lambda x: quad(lambda t: m*sin(t)**2/sqrt(1 - m*sin(t)**2), linspace(0, x, 9))
    a = b*(1 - m*s**4)/(2*s*c*d)
    return s, c, d, b, a, a - a*a + b*E(phi), E

def solve(phi):                                # C = 0 by bisection between m = 0 and m = 1
    lo, hi = mpf(0), mpf(1) - mpf(10)**-30
    assert data(phi, lo)[5] < 0 < data(phi, hi)[5]
    for _ in range(130):
        mid = (lo + hi)/2
        if data(phi, mid)[5] < 0: lo = mid
        else: hi = mid
    return (lo + hi)/2

print("phi     m          C-resid  p        R0(n=1)  r(n=1)   max/min  d/c    residual of (1), of U', of S and F equations")
for phi in [mpf(1), pi/3, mpf('1.2'), mpf('1.4'), mpf('1.5'), mpf('1.56')]:
    m = solve(phi); s, c, d, b, a, C, E = data(phi, m); K = ellipk(m); p = 2*K/b
    sn = lambda u: ellipfun('sn', u, m=m)
    U = lambda t: b/(2*s*c*d)*(1 - m*s*s*sn(b*(t - mpf(1)/2))**2)*(1 - m*s*s*sn(b*(t + mpf(1)/2))**2)
    R = p*a*a - 2*b*E(pi/2); r = p - 1
    J = lambda t: U(t)*U(t - 1)/R
    ts = [mpf(k)*p/7 + mpf('0.0123') for k in range(7)]
    I = lambda f, x, y: quad(f, linspace(x, y, 13))
    e1 = max(abs(U(t) - R*I(J, t, t + 1)) for t in ts)
    e2 = max(abs(diff(U, t) - U(t)*(U(t + 1) - U(t - 1))) for t in ts)
    e3 = max(max(abs(U(t)/R - 1 + I(J, t - r, t)), abs(U(t - 1) - R*I(J, t - 1, t))) for t in ts)
    q = ((d + c - c*d)/(d - c + c*d))**2
    assert abs(q - U(0)/U(K/b)) < mpf(10)**-20 and d <= 4*c
    f = lambda x, k=5: mp.nstr(x, k)
    print(f(phi, 5), f(m, 7), f(C, 2), f(p, 6), f(R, 6), f(r, 6), f(q, 5), f(d/c, 4), f(e1, 2), f(e2, 2), f(e3, 2), " S from", f(U(K/b)/R, 4), "to", f(U(0)/R, 4))
for mm in ('0.5', '0.65'): print("phi = pi/3, m =", mm, " C =", mp.nstr(data(pi/3, mpf(mm))[5], 5))
print("section 5, phi = pi/3 for all m between 0.5 and 0.65 (is the bracket for m narrow enough?)")
for mm in ('0.5', '0.55', '0.576', '0.6', '0.65'):
    m = mpf(mm); s, c, d, b, a, C, E = data(pi/3, m); p = 2*ellipk(m)/b
    print("  m =", mm, " r =", mp.nstr(p - 1, 6), " p a^2 - 2 b E =", mp.nstr(p*a*a - 2*b*E(pi/2), 6), " max/min =", mp.nstr(((d + c - c*d)/(d - c + c*d))**2, 5))
print("section 4: 2 s (1 + 1/phi) + c on [1, pi/2), largest value", mp.nstr(max(2*sin(x)*(1 + 1/x) + cos(x) for x in linspace(mpf(1), pi/2, 2001)), 6), "and 3 without s and with c = 1 is 5")
