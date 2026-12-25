"""Exact check (fractions only) of every numerical inequality used in BEWEIS.md.

exp(-x) for rational x > 0 is enclosed by Taylor sums of exp(x/2^k) with an explicit
remainder, followed by k squarings.  Nothing here uses floating point for a decision;
floats appear only in the printed output.
"""
from fractions import Fraction as F

GRID = 10**40


def down(q):
    return F((q.numerator * GRID) // q.denominator, GRID)


def up(q):
    return -down(-q)


def exp_neg(x):
    """Rational (lo, hi) with lo <= exp(-x) <= hi, for rational x >= 0."""
    x = F(x)
    k = 0
    while x / 2**k > F(1, 2):
        k += 1
    y = x / 2**k
    term, total = F(1), F(1)
    for n in range(1, 30):
        term = term * y / n
        total += term
    lo, hi = down(1 / (total + 2 * term)), up(1 / total)  # tail < 2*term for y <= 1/2
    for _ in range(k):
        lo, hi = down(lo * lo), up(hi * hi)
    return lo, hi


def lo(x):
    return exp_neg(x)[0]


def hi(x):
    return exp_neg(x)[1]


C0, C, K = F(1, 40), F(4), 400
TOTAL = C0 + C
ok = True


def check(name, left, right):
    """Checks left < right."""
    global ok
    good = left < right
    ok &= good
    print(f"{'ok ' if good else 'BAD'} {name}: {float(left):.8f} < {float(right):.8f}")


# sanity of the exponential
assert lo(1) < F(36787944118, 10**11) < hi(1) + F(1, 10**10)
assert lo(1) <= hi(1) and hi(1) - lo(1) < F(1, 10**30)

e8 = hi(8)              # upper bound for eps = exp(-8)
SIG = (1 - e8) ** 2     # lower bound for sigma = (1-eps)^2
L, U = F(1, 50), F(1, 20)
eta = K * hi(K * L)     # K exp(-K L)

print("-- low window [1/50, 1/20]")
low_min = C0 * lo(U) * (1 - hi(K * L))
low_max = C0 + C * (e8 + (U + hi(K * L)) * U)
check("V stays above 1/50", L, low_min)
check("V > 0.0237", F(237, 10**4), low_min)
check("V stays below 1/20", low_max, U)
check("V < 0.0365", low_max, F(365, 10**4))
q_low = C0 * (1 + eta) + C * ((e8 + U) * (1 + eta) + U + hi(K * L))
check("contraction factor q", q_low, F(46, 100))

print("-- high window [3, 5]")
high_min = C * SIG * (1 - hi(3)) ** 2
check("V stays above 3", 3, high_min)
check("V > 3.6", F(36, 10), high_min)
check("V stays below 5", TOTAL, 5)
eta3 = K * hi(K * 3)
q_high = C0 * hi(3) * (1 + eta3) + C * ((e8 + 1) * hi(3) * (1 + eta3) + hi(3))
check("contraction factor q", q_high, F(41, 100))

print("-- exactly three equilibria")
check("(0, 1/50]: G(J)/J > 1.22", F(122, 100), C0 * lo(L) * (1 - hi(K * L)) / L)
small = F(1, 10**8)
check("4 exp(-20) negligible", 4 * hi(20), small)
for J in (F(1, 20), F(1, 5)):
    check(f"[1/20, 1/5]: convex upper bound for G-J at {J}", C0 + 4 * e8 + 4 * J * J - J + small, F(-13, 1000))
c1 = C0 + 4 * e8
for J in (F(1, 5), F(9, 5)):
    a, b = lo(J), hi(J)
    check(f"[1/5, 9/5]: lower bound for G'-1 at {J}", F(9, 100) + F(1, 10**6), 8 * SIG * a * (1 - b) - 1 - c1 * b)
check("remainder in G' on [1/5, 9/5]", 2000 * hi(80), F(1, 10**6))
check("[9/5, 27/10]: G > 2.78", F(278, 100), C * SIG * (1 - hi(F(9, 5))) ** 2)
check("[27/10, 3]: G > 3.47", F(347, 100), C * SIG * (1 - hi(F(27, 10))) ** 2)

print("-- temporary cap at 1/20")
check("early phase, V > 1/20", U, C * SIG * (1 - hi(3)) * (1 - hi(L)))

print("-- all rates within 1e-5 (Theorem 3)")
h = F(1, 10**5)
gap = TOTAL * h + h
check("low window, lower end", L, low_min - gap)
check("low window, upper end", low_max + gap, U)
check("high window, lower end", 3, high_min - gap)
check("high window, upper end", TOTAL + gap, 5)
extra = TOTAL * (1 + 3 * 402) * h + (402 + h) * h
check("contraction factor, low", q_low + extra, F(52, 100))
check("contraction factor, high", q_high + extra, F(52, 100))
check("cap, early phase", U, C * SIG * (1 - hi(3)) * (1 - hi(L)) - gap)

print("-- mosquitoes, M = 1000 (Theorem 4)")
M = 1000
check("low window, lower end", L, low_min * (1 - L / M))
check("low window, upper end", low_max, U)
check("high window, lower end", 3, high_min * (1 - F(3, M)))

print("-- local basins (Theorem 2)")
# J_low in (0.0288, 0.0289), J_high in (3.825, 3.826): see equilibria.py
check("low: rho = 1/250", F(1, 250) / (1 - F(46, 100)), F(288, 10**4) - L)
check("low: rho = 1/250, upper side", F(1, 250) / (1 - F(46, 100)), U - F(289, 10**4))
check("high: rho = 2/5", F(2, 5) / (1 - F(41, 100)), F(3825, 1000) - 3)
check("high: rho = 2/5, upper side", F(2, 5) / (1 - F(41, 100)), 5 - F(3826, 1000))

print("ALL OK" if ok else "FAILED")
raise SystemExit(not ok)
