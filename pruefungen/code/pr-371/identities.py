"""Hand-proof check for pull request 371: the identities of BEWEIS.md, exactly with sympy, and (2) at random points."""
import random, sympy as sp
c, d, m, r, S, z, f, F, L, v = sp.symbols('c d m rho S z f F L v', positive=True)  # L stands for ln(S/rho)
a, q = 1 - r, c + d + m
T = q/((c+m)*(d+m)); Js = a/T; zs = c*a/q; K = d*a/q
ok = lambda name, e: print(f"{name}: {'ok' if sp.simplify(e) == 0 else 'FAILS'}")
ok("1/T = m + cd/(c+d+m)", 1/T - m - c*d/q)
ok("z* = c J*/((c+m)(d+m))", zs - c*Js/((c+m)*(d+m)))
ok("1 - rho - z* = J*/(c+m)", 1 - r - zs - Js/(c+m))
# Lemma A: f*(right - left), then (3) with rho = S v^2 and ln(S/rho) = -2 ln v
g = a*L + a*(f-a)*(f-(1-S))/f - f*(1-r/S)
e = 1 - S
ok("Lemma A, form after (3)", f*g - (e*(r/S)*f**2 - a*f*(a+e-L) + a**2*e))
ok("Lemma A, (3)", (2*e*v - S*(v-1)**2) - (2 - S*v**2 - S + 2*(v-1)))
ok("Lemma A, squares", e*v**2*f**2 - a*f*(2*e*v - S*(v-1)**2) + a**2*e - (e*(v*f-a)**2 + a*f*S*(v-1)**2))
# Lemma B: U' from (1), and the two parts of D
dS, dz = m*(1-S) + d*z - S*F, c*(1-S) - q*z
dU = dS*(1-r/S) + K*dz*(1-zs/z)
D = Js*L - (m*(1-S)+d*z)*(1-r/S) - K*(1-zs/z)*dz
ok("Lemma B, (4)", dU - (Js*L - S*F + r*F - D))
ok("Lemma B, two parts", D - m*(a*L-(1-S)*(1-r/S)) - c*d/q*g.subs(f, q*z/c))
ok("Lemma B, m-part", (1-S)*(1-r/S) - a*(1-r/S) + (S-r)**2/S)
# section 5 (iii): derivative of S + z, with y = 1 - S - z
ok("(S+z)' = (c+m)y - J", dS + dz - ((c+m)*(1-S-z) - S*F))
from math import log
random.seed(371); worst = 1e9; n = 10**6
for _ in range(n):
    R, s, x = random.random(), random.random(), 10**random.uniform(-3, 3)
    if min(R, s) < 1e-9: continue
    A = 1 - R
    worst = min(worst, (A*log(s/R) + A*(x-A)*(x-(1-s))/x - x*(1-R/s))/(1 + x + 1/x + 1/s))
print(f"(2) at {n} random points, smallest scaled difference: {worst:.1e}")
bad = 0
for _ in range(n):
    R, s, x = random.random(), random.random(), 10**random.uniform(-3, 3)
    A = 1 - R
    bad += min(R, s) > 1e-9 and A*log(s/R) + A*(x-A)*(x-(1-s))/x < 1.1*x*(1-R/s) - 1e-9
print(f"control, left side of (2) times 1.1: {bad} violations found")
