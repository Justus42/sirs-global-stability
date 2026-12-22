"""Machine proof of step 3 with z3 (nonlinear real arithmetic, exact): each negated claim must be unsatisfiable.

Two levels: the auxiliary inequalities of SATZ.md, and per sign pattern the claim R > W itself (case 3 in two parts).
Controls drop one hypothesis and must be satisfiable.  Queries run in parallel.  Usage: python3 cases.py [seconds]
"""
import sys
import time
from multiprocessing import Pool

from z3 import Not, Or, Real, Reals, Solver, sat, unsat

limit = int(sys.argv[1]) if len(sys.argv) > 1 else 120
T, G, tau, s, e, w = Reals('T G tau s e w')          # s, e, w stand for sigma, epsilon, w
f, c, psi, z, t = Reals('f c psi z t')
h = (T + G) / 2 - 1
M = (T * G + 1) / 2 - h
circle = (T - 2) * (T - 2) + (G - 2) * (G - 2) < 4
B = [T >= 1, T <= G, G <= T + 2, circle]
vh = e + (1 + e) * w
tR = tau * tau * s * s / 2 + e * e / 2 + h * tau * s * vh + M * vh * vh - (1 - h) * e * vh      # tau * R
W1 = s * e * w * (1 + w) - w * w                                                              # (1 + w) * W
state = [tau > 0, s >= -1, e > -1, w > -1]
K = f * f / 2 - h * f + c * c / 2 - (1 - h) * c + M - c * f


m, b, d = Reals('m b d')
P = [f > 0, c > 0, c < 1, z > 0, z < 1, f * z <= T]
Psi1 = (f * f / 2 - h * f + c * c / 2 - (1 - h) * c + M) * (1 - c * z) - c * f * z * (1 - c)     # (1 - c z) * Psi
claim = tR * (1 + w) > tau * W1
# case 3 in the notation of SATZ.md: b = |sigma|, d = |eps|, z = d - (1-d) w; part 1 divided by z^2, m = tau b/z, c = d/z
R3 = m * m / 2 + c * c / 2 + h * m + M - (1 - h) * c
QUERIES = [
    ('h >= 0 and T >= h', B + [Or(h < 0, T < h)], unsat),
    ('(7)', B + [t * t / 2 + (1 - h) * t * z + M * z * z <= 0, z != 0], unsat),
    ('K >= 0 on [0,T] x [0,1]', B + [f >= 0, f <= T, c >= 0, c <= 1, K < 0], unsat),
    ('Psi >= 0, f <= T', B + P + [f <= T, Psi1 < 0], unsat),
    ('Psi >= 0, f > T', B + P + [f > T, Psi1 < 0], unsat),
    ('control: Psi >= 0 without f z <= T', B + P[:-1] + [Psi1 < 0], sat),
    ('control: K >= 0 for T > G', [T >= 1, G >= 1, circle, f >= 0, f <= T, c >= 0, c <= 1, K < 0], sat),
    ('sigma eps w <= 0: W <= 0', state + [s * e * w <= 0, W1 > 0], unsat),
    ('case 1 (+,+,+)', B + state + [s > 0, e > 0, w > 0, Not(claim)], unsat),
    ('case 2 (-,+,-)', B + state + [s < 0, e > 0, w < 0, Not(claim)], unsat),
    ('case 3 (-,-,+), z <= 0: W <= 0', [b > 0, b <= 1, d > 0, d < 1, w > 0, d - (1 - d) * w <= 0,
                                        b * d * w * (1 + w) - w * w > 0], unsat),
    ('case 3 (-,-,+), z > 0: W < b z', [b > 0, b <= 1, d > 0, d < 1, w > 0, d - (1 - d) * w > 0,
                                        b * d * w * (1 + w) - w * w >= b * (d - (1 - d) * w) * (1 + w)], unsat),
    ('case 3 (-,-,+), z > 0: R >= b z', B + [m > 0, c > 1, R3 < m], unsat),
    ('case 4 (+,-,-)', B + state + [s > 0, e < 0, w < 0, tau * s <= T, Not(claim)], unsat),
    ('control: case 4 without tau sigma <= T', B + state + [s > 0, e < 0, w < 0, Not(claim)], sat),
]


def ask(i):
    name, hyp, want = QUERIES[i]
    start, S = time.time(), Solver()
    S.set('timeout', 1000 * limit)
    S.add(*hyp)
    res = S.check()
    verdict = 'UNDECIDED' if res not in (sat, unsat) else 'as expected' if res == want else 'UNEXPECTED'
    return f'{name}: {res}, {verdict} ({time.time() - start:.1f} s)'


if __name__ == '__main__':
    with Pool(4) as pool:
        for line in pool.imap(ask, range(len(QUERIES)), chunksize=1):
            print(line, flush=True)
