"""Rigorous results of the review.  Usage: certify.py [part]   (parts run independently)"""
import sys
from ball import *
S = lambda *h: [(x, x) for x in h]                     # step values of H
def ex(d, b, H, w, g, J): return dict(d=d, b=b, H=H, w=w, g=g if isinstance(g, list) else [g] * len(d), J=J)
SEV2 = [Fr(x, 100) for x in (75, 25, 81, 82, 25, 73)]
SEV10 = [Fr(x, 10) for x in (16, 3, 17, 16, 3, 15)]
C = {
 # the three examples of the PR
 "M10": (ex([2, 2, 71], [4, 3, 1], S(1, 4, 1), "1/10", 52, "3/100"), .06 + 1.64j, True),
 "M5": (ex(["3/2", "3/2", 72], [5, 3, 1], S(1, 5, 1), "1/5", 52, "1/20"), .05 + 2.14j, True),
 "M2": (ex([1, 1, 73], [15, 6, 1], S(1, 15, 1), "1/2", 52, "1/25"), .25 + 3.24j, True),
 # contrast 3 at 10 years, 9 at 2 years
 "contrast 3, 10 years": (ex(["17/10", "83/50", "1791/25"], [3, "5/2", 1], S(1, 3, 1), "1/10", 52, "47/1000"), .012 + 1.86j, True),
 "contrast 9, 2 years": (ex(["23/25", "24/25", "1828/25"], [9, "9/2", 1], S(1, 9, 1), "1/2", 52, "33/500"), .05 + 3.21j, True),
 # susceptibility CONSTANT (condition 1 holds): step H, and Lipschitz H with H(omega) = 0
 "b constant, step H 1-10-1": (ex([1, 1, 73], [1, 1, 1], S(1, 10, 1), "1/10", 52, "1/5"), .03 + 3.2256j, True),
 "b constant, step H 1-20-1": (ex([1, 1, 73], [1, 1, 1], S(1, 20, 1), "1/10", 52, "1/5"), .1265 + 3.2355j, True),
 "b constant, Lipschitz H": (ex(["1/2", 1, 1, "135/2", 5], [1] * 5, [(1, 1), (1, 20), (20, 1), (1, 1), (1, 0)], "1/10", 52, "1/5"), .048 + 3.243j, True),
 # variant K, h*pi CONSTANT, recovery depends on age: 14 days in the second group, 3.5 days otherwise (w constant)
 "variant K, h constant, g 104-26-104": (ex([2, 2, 71], [4, 3, 1], S(1, 1, 1), "1/10", [104, 26, 104], "3/100"), .0536 + 1.742j, False),
 # susceptibility and infectiousness are the SAME step function (proportionate mixing by contact numbers)
 "b = h": (ex(["9/10", "3/5", "1/10", "367/5"], [5, 1, 30, 1], S(5, 1, 30, 1), "1/10", 52, "1/10"), .273 + 2.98j, True),
 # seven steps: milder contrasts than in the table of the PR
 "contrast 7, 2 years": (ex([a * Fr(9, 10) for a in SEV2] + [75 - sum(SEV2) * Fr(9, 10)], [7, 1, "7/2", 7, 1, "71/20", 1], S(1, 1, 7, 1, 1, 7, 1), "1/2", 52, "111/1000"), .034 + 3.3j, True),
 "contrast 11/4, 10 years": (ex([a * Fr(8, 10) for a in SEV10] + [75 - sum(SEV10) * Fr(8, 10)], ["11/4", 1, "9/5", "11/4", 1, "11/5", 1], S(1, 1, "11/4", 1, 1, "11/4", 1), "1/10", 52, "7/100"), .0286 + 2.149j, True),
}
for k, (e, z, usual) in C.items():
    if len(sys.argv) < 2 or k in sys.argv[1:]:
        e, c = certify(k, e, z, usual)
        if k in ("M10", "M5", "M2"): unique(e, c)
