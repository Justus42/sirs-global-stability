"""Reviewer's own check of equation (C) in BEWEIS.md of PR 329, written from the definition
1 + F(1 - E exp(-z zeta))/z = p^(z), F = (R0-1)/E zeta, z != 0. Not derived from instab.py."""
import mpmath as m, numpy as np
from mpmath import mpf, mpc, iv
m.mp.dps = 25
def C(R0, Ez, ph, zh):
    F = mpf(R0 - 1) / Ez
    return lambda z: 1 + F * (1 - zh(z)) / z - ph(z)
def count(f, x0, x1, y0, y1, n=3000):
    """Zeros in a rectangle by the argument principle; second value: largest phase step (must be < pi)."""
    p = np.concatenate([np.linspace(x0, x1, n) + 1j*y0, x1 + 1j*np.linspace(y0, y1, n),
                        np.linspace(x1, x0, n) + 1j*y1, x0 + 1j*np.linspace(y1, y0, n)])
    v = np.array([complex(f(mpc(q))) for q in p]); a = np.angle(v[1:] / v[:-1])
    return round(float(a.sum() / (2*np.pi)), 6), round(float(abs(a).max()), 3)
A = C(2, 11, lambda z: 1/(1+z), lambda z: m.exp(-10*z)/(1+z))
B = C(2, 6, lambda z: (1-m.exp(-z))/z, lambda z: m.exp(-6*z))
print("1. table rows of BEWEIS.md section 5")
print("A root", m.nstr(m.findroot(A, mpc(.02, .4)), 12), " B root", m.nstr(m.findroot(B, mpc(.07, .7)), 12))
print("zeros with 0<Re<3, 0.05<Im<6: A", count(A, 1e-6, 3, .05, 6), " B", count(B, 1e-6, 3, .05, 6))
# strict: Rouche on |z-z0| = r with f ~ f'(z0)(z-z0); needs |f'(z0)| r > |f(z0)| + M r^2/2, M >= sup |f''| for Re z >= 0
iv.dps = 25
ex = lambda k, x, y: (iv.exp(-k*x)*iv.cos(k*y), -iv.exp(-k*x)*iv.sin(k*y))
ab = lambda u: iv.sqrt(u[0]**2 + u[1]**2)
def rouche(z, f, d, M, r='0.001'):
    x, y, r = iv.mpf(z[0]), iv.mpf(z[1]), iv.mpf(r)
    return bool((ab(d(x, y))*r - ab(f(x, y)) - M*r*r/2).a > 0) and bool((x - r).a > 0)
def fA(x, y): E = ex(10, x, y); return 11*(x*x-y*y)+x+1-E[0], 22*x*y+y-E[1]
def dA(x, y): E = ex(10, x, y); return 22*x+1+10*E[0], 22*y+10*E[1]
def fB(x, y): E, G = ex(6, x, y), ex(1, x, y); return 6*x-5-E[0]+6*G[0], 6*y-E[1]+6*G[1]
def dB(x, y): E, G = ex(6, x, y), ex(1, x, y); return 6+6*E[0]-6*G[0], 6*E[1]-6*G[1]
print("strict (intervals, Rouche, radius 0.001, Re > 0): A", rouche(('0.0189495', '0.3864899'), fA, dA, 122),
      " B", rouche(('0.0667986', '0.7030365'), fB, dB, 42),
      " control at a wrong point:", rouche(('0.03', '0.3864899'), fA, dA, 122))
print("2. Satz 4: theta*Re w -> 4 pi^2 m/(R0-1), theta*(Im w - 2 pi) -> -2 pi E eta")
U = lambda a, b: (lambda z: (m.exp(-a*z) - m.exp(-b*z)) / ((b-a)*z))
for nm, ph, eh, Ee, mm in (("fixed 1", U(0, 1), lambda z: m.exp(-z), 1, mpf(1)/2),
                           ("latent 2, infectious 1", U(2, 3), lambda z: m.exp(-3*z), 3, mpf(5)/2)):
    for R0 in (mpf('1.1'), 2, 8):
        for th in (10**3, 10**5):
            f = C(R0, Ee+th, ph, lambda z: eh(z)*m.exp(-th*z))
            pre = (4*m.pi**2*mm/(R0-1), -2*m.pi*Ee)
            w = m.findroot(lambda w: f(w/th), mpc(pre[0]/th, 2*m.pi+pre[1]/th) if th > 10**4 or R0 > 1.5 else mpc(.1, 6))
            print(f"{nm}, R0 {m.nstr(R0,3)}, theta {th}: {m.nstr(w.real*th,7)} / {m.nstr(pre[0],7)}   {m.nstr((w.imag-2*m.pi)*th,6)} / {m.nstr(pre[1],6)}")
print("3. infinite mean generation time: P(eta>t) = (1+t)^-1.5, infectivity constant during eta (E eta = 2, allowed by K1)")
def ph(z): return mpf(1)/2 * m.exp(z) * m.sqrt(z) * m.gammainc(mpf(-1)/2, z)
for th in (10**2, 10**3, 10**4, 10**5):
    f = C(2, 2+th, ph, lambda z: (1 - 2*z*ph(z)) * m.exp(-th*z))
    w = m.findroot(lambda w: f(w/th), mpc(.3, 6)); print("theta", th, "w =", m.nstr(w, 8), " |f|", m.nstr(abs(f(w/th)), 3))
print("4. Satz 5, fixed immunity zeta: predicted Re z = w/(zeta F) int sin(wt)p")
for ze in (mpf('1.5'), 3, 6):
    for R0 in (50, 5000):
        f = C(R0, ze, U(0, 1), lambda z: m.exp(-ze*z)); om = 2*m.pi/ze
        z = m.findroot(f, mpc(0, om)); print(ze, R0, m.nstr(z.real, 7), m.nstr(om/(R0-1)*(1-m.cos(om))/om, 7))
print("5. Scarabel et al.: gamma duration mean 5, infectivity exp(-kd a), R0 2.2, kd 4.2")
def scar(j, kd=mpf('4.2'), R0=mpf('2.2')):
    r = mpf(j)/5; K = lambda z: (r/(r+z))**j; G = lambda z: (1-K(z))/z
    return C(R0, 5, lambda z: G(z+kd)/G(kd), K)
for j in (8, 8.2, 8.3, 8.32, 8.4, 9): print(j, "zeros with 0<Re<1.5, 0.05<Im<12:", count(scar(j), 1e-7, 1.5, .05, 12, 1500))
