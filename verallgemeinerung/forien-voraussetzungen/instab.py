"""Float check of the two asymptotic instability formulas and one interval (Krawczyk) check."""
from mpmath import mp, iv, mpf, mpc, findroot, exp, pi
import math
mp.dps = 30
# A: infectious period Exp(1), then fixed immunity th; z^2+a z+a(1-exp(-th z))=0, a=(R0-1)/(1+th)
print("A: R0, theta, Re(z)*theta, prediction 4 pi^2/((R0-1) theta)")
for R0 in (1.2, 2, 5):
    for th in (30, 100, 1000, 10000):
        a = mpf(R0-1)/(1+th); g = lambda z: z*z+a*z+a*(1-exp(-th*z))
        z = findroot(g, mpc(mpf(1)/th**1.5*0.1, 2*pi/th)); print(R0, th, mp.nstr(z*th, 8), mp.nstr(4*pi**2/((R0-1)*th), 6))
# B: infectivity R0 on [0,1), immunity ends at age zeta; 1+F(1-exp(-zeta z))/z=(1-exp(-z))/z, F=(R0-1)/zeta
print("B: zeta, R0, root near 2 pi i/zeta, sign predicted by 1-cos(2 pi/zeta) > 0")
for ze in (1.5, 3, 6):
    for R0 in ((5, 50, 500) if ze == 1.5 else (2, 5, 50, 500)):
        F = mpf(R0-1)/ze; g = lambda z: z+F*(1-exp(-ze*z))-(1-exp(-z))
        print(ze, R0, mp.nstr(findroot(g, mpc(0, 2*pi/ze)*0.9), 8))
# Krawczyk for A, theta=10, R0=2 on a square around the float root
iv.dps = 30
def kraw(f, df, z0, r):
    z0 = mpc(z0); C = 1/df(z0)
    X = iv.mpc(iv.mpf([z0.real-r, z0.real+r]), iv.mpf([z0.imag-r, z0.imag+r]))
    c = iv.mpc(z0.real, z0.imag); Ci = iv.mpc(C.real, C.imag)
    K = c - Ci*f(c) + (1-Ci*df(X))*(X-c)
    return K, (K.real in X.real) and (K.imag in X.imag)
def E(z, k):   # exp(-k z) for interval or point z
    if isinstance(z, mpc): return exp(-k*z)
    m = iv.exp(-k*z.real); return iv.mpc(m*iv.cos(k*z.imag), -m*iv.sin(k*z.imag))
f = lambda z: 11*z*z+z+1-E(z, 10); df = lambda z: 22*z+1+10*E(z, 10)
z0 = findroot(lambda z: 11*z*z+z+1-exp(-10*z), mpc(0.019, 0.386)); print("A 10,2:", z0, kraw(f, df, z0, mpf('1e-6')))
f = lambda z: 6*z-5-E(z, 6)+6*E(z, 1); df = lambda z: 6+6*E(z, 6)-6*E(z, 1)
z0 = findroot(lambda z: 6*z-5-exp(-6*z)+6*exp(-z), mpc(0.0668, 0.703)); print("B 6,2:", z0, kraw(f, df, z0, mpf('1e-6')))
# C: Scarabel, Coldwell, Cassidy 2511.09196: duration gamma(j, mean 5), infectivity b exp(-kd a), susceptible at once
print("C: j, kd, R0, rightmost root found (positive real part = unstable)")
def scar(j, kd, R0, tau=5):
    r = mpf(j)/tau; K = lambda z: (r/(r+z))**j          # Laplace transform of the duration
    G = lambda z: (1-K(z))/z                             # ... of its survival function
    F = mpf(R0-1)/tau; h = lambda z: 1+F*G(z)-G(z+kd)/G(mpf(kd)); best = None
    for x in (-0.1, 0, 0.1):
        for k in range(1, 30):
            try: z = findroot(h, mpc(x, 0.15*k))
            except Exception: continue
            if abs(h(z)) < 1e-15 and z.imag > 1e-3 and abs(z.real) < 2 and (best is None or z.real > best.real): best = z
    return best
for p in ((20, 2, 2.2), (8, 4.2, 2.2), (9, 4.2, 2.2), (20, 0.1, 2.2), (20, 3.795, 3.75)): print(*p, mp.nstr(scar(*p), 8))
# D: critical R0 of Diekmann and Montijn 1982 (their time unit is zeta): infectivity constant on [0,1), zeta = 6
from mpmath import sin, cos
be = mpf(1)/6                                                          # kernel b = 6 on [0, 1/6]
S_ = lambda y: (1-cos(be*y))/(be*y)                                    # integral of b(t) sin(y t)
C_ = lambda y: sin(be*y)/(be*y)                                        # integral of b(t) cos(y t)
R = lambda y: 1 + S_(y)*y/(1-cos(y))                                   # (3.4)
y = findroot(lambda y: C_(y) + (1-R(y))*sin(y)/y - 1, 3.6)             # first equation of (3.1), in (pi, 2 pi)
print("D: zeta 6: b_1 =", mp.nstr(2*S_(2*pi), 6), " critical R0 =", mp.nstr(R(y), 10), " frequency", mp.nstr(y/6, 8))
