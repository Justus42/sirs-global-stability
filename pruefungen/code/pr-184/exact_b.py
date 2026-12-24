"""PR 184, model B example, exact: two equilibria with infection at threshold number 0.52.  With D = disease deaths per head and time, everything is rational in D."""
from fractions import Fraction as Q
b, dl, al, ka, ga, da, dy = Q(1, 20), Q(20), Q(1, 5), Q(0), Q(1, 20), Q(20), Q(0)
r, rho, e = al + ka + b + da, ga + b + dy, dl + b


def R(D):
    q = al / (rho - D)
    a = D / (da + dy * q)
    y, z = q * a, (ka * a + ga * q * a) / (e - D)
    x = 1 - a - y - z
    ok = D < rho and x > 0
    k = al / (r * rho) / q          # only the second stage infects
    return (r - D) / x * k, ok, tuple(float(v) for v in (x, a, y, z))


for t in ("1/1000", "48/1000", "49/1000", "90/1000", "989/10000", "99/1000"):
    v, ok, s = R(Q(t))
    print("D=%-9s admissible %s  threshold number exact %s = %.6f  above 0.52: %s  shares %s" % (t, ok, str(v)[:40], v, v > Q(52, 100), ["%.5f" % q for q in s]))
