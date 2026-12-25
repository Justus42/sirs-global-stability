"""Symbolic check of the identities in section 5 of the report (own derivation, sympy)."""
from sympy import *

S, I, b, d, D, h, mu, g, k = symbols("S I beta delta Delta h mu gamma kappa", positive=True)  # D = other waning rate
P = (1 - I) / S


def hprime(kap=1, m=0):
    """h' from S2 = h S, where S2 solves the model with rate D, kap*I infected and the same (scaled) incidence."""
    dS = m - b*S*I + d*(1 - S - I) - m*S
    dS2 = m - kap*b*S*I + D*(1 - kap*I - h*S) - m*h*S
    return (dS2 - h*dS) / S


print("(a):", simplify(hprime() + (D-d)*h - (h-1)*b*I + (d*h-D)*P))
print("(a) with births:", simplify(hprime(1, mu) + (D-d)*h - (h-1)*(b*I - mu/S) + (d*h-D)*P))
print("theorem 4 identity:", simplify(S*(hprime(k) + (D-d)*h) + (k-h)*b*S*I + (k*D-d*h)*I + (d*h-D)))
# theorem 2: solve the year-to-year difference for h, then (a) for e
DP, DI, m, md, e = symbols("DP DI m md e")
hs = solve(Eq((d*h - d - e)*DP, (h-1)*b*DI), h)[0]
print("h - 1 - e m:", simplify(hs - 1 - e*DP/(d*DP - b*DI)))
H = 1 + e*m
a = e*md + e*H - (H-1)*b*I + (d*H - d - e)*Symbol("P")
print("e formula:", simplify(solve(simplify(a/e), e)[0] - (-md - 1 + m*b*I + Symbol("P") - d*m*Symbol("P"))/m))
# births: DP = 0 and DI != 0 forces beta (1-I(t)) S(t+1) = mu
I1, S1 = symbols("I1 S1", positive=True)
S1v = (1-I1)*S/(1-I)            # DP = 0
sol = solve(Eq(b*(I1-I), mu*(1/S1v - 1/S)), b)[0]
print("births, exceptional beta:", simplify(sol*(1-I)*S1v - mu))
