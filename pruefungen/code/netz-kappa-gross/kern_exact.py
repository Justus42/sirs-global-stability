"""Own check, exact rationals: the algebra of the kernel (section 5).  Logs are replaced by free symbols, chi is free."""
from fractions import Fraction as Fr
import random
random.seed(7)
def rq(lo=1, hi=40): return Fr(random.randint(lo, hi), random.randint(1, 40))
cnt = 0
for _ in range(4000):
    z, s, M, c, be, Ls, Lz = [rq() for _ in range(7)]
    for case in (1, 2):
        b = be if (be <= 1) == (case == 1) else 1 / be
        q = max(Fr(1), b); d = 1 + b
        B = s - M + b * z; sig = (1 - c * c) / q; W = d / M - 1
        ker = (z / s - 1 - Lz + Ls) - (z - 1 - Lz) + sig * B + W * (B / q - (z - 1))
        e = s + 1 - (1 - b) * z if case == 1 else s + b
        assert ker == Ls + z / s - 1 - (d + c * c * (s + b * z)) / q + (c * c * M + d * e / M) / q      # (8)
        K0 = Ls + ((d + b * b * z) / s - 1 - b * c * c * z if case == 1 else (d + z) / s - 1 - c * c * z)
        kers = (z / s - 1 - Lz + Ls) - (z - 1 - Lz) + sig * b * z + (d / s - 1) * (b * z / q - z + 1)
        assert kers == K0                                                                            # (11)
        # step 3/4: pick p,  critical point R = d p, t from it, value with ln s >= 1 - 1/s
        p = Fr(random.randint(1, 39), 40); eta = 1 - p
        t = d * p * p - p + 1 - b if case == 1 else p * (d * p - b)
        if t != 0:
            S = t / p
            Rq = d * (t + p - 1 + b) if case == 1 else d * (t + b * p)
            assert Rq == (d * p) ** 2
            zz = 1 / p; c2 = p
            K = (1 - 1 / S) + zz / S - 1 - (d + c2 * (S + b * zz) - 2 * d * p) / q
            bound = eta * (1 / t - 1 - d * eta / q)
            assert K == bound
            if case == 1: assert t * (1 + d * eta) == 1 - b * eta - 2 * b * d * eta**2 + d * d * eta**3
        cnt += 1
print("exact identities (8),(11), critical points:", cnt, "random rational cases, all equal")
