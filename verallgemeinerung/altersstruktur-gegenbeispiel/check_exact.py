"""The numerical steps of the hand proof in BEWEIS.md with fractions only (no libraries).

Bounds used: 1/S_n(x) >= exp(-x) >= (1 - x/n)^n for 0 <= x < n, S_n the Taylor sum of exp.
"""
from fractions import Fraction as Q


def up(x, n=60):
    t = s = Q(1)
    for k in range(1, n):
        t = t * x / k
        s += t
    return 1 / s


def lo(x, n=4096):
    return (1 - Q(x) / n) ** n


def ok(name, cond):
    print("ok  " if cond else "FAIL", name)
    assert cond


J = Q(1, 10000)
ok("J0: i/J > 8/100", lo(J * 2021) * (lo(5 * J) - up(Q(20))) / (10 - J) > Q(8, 100))
J = Q(1, 400)
s22 = up(2020 * J) + (1 - lo(20 * J))
ok("J1: i/J < 58/10000", up(Q(20)) / J + s22 / (10 - J) < Q(58, 10000))
J = Q(1, 5)
s20 = up(20 * J)
r20 = 1 - s20 - J * s20 / (10 - J)
s22 = r20 * lo(J) * (1 - up(Q(10)))
ok("J2: i/J > 3/100", s22 * (lo(5 * J) - up(Q(20))) / (10 - J) > Q(3, 100))
J = Q(8)
ok("J3: i/J < 58/10000", up(Q(20)) / J + up(2 * J) / (10 - J) < Q(58, 10000))
