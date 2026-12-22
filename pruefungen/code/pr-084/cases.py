"""Reviewer's check of every inequality used in PR 84, steps 2 and 3, with z3 (exact real arithmetic).

Each claim is proved by showing that its negation has no solution ('unsat').  The last block are controls that must be 'sat'.
Phi enters through S = sqrt(s) or through the bounds proved here.  Needs z3-solver.
"""
import sys
import time
from multiprocessing import Pool

import z3

Q = z3.Q
R = z3.Real
al, ga, ka, nu, de, m, n, t, p, b, K, s, S, v, c = [R(i) for i in 'al ga ka nu de m n t p b K s S v c'.split()]
C = {}


def claim(name, hyp, concl):
    C[name] = (hyp, z3.Not(z3.And(*concl) if isinstance(concl, list) else concl))


# ---- step 2 -------------------------------------------------------------------------------------------------------
L_ = [de > 0, de <= Q(1, 6), nu >= 0, nu <= 1]
low = L_ + [m >= 1, ka >= 0, ka <= 1, m >= ka, (m - ka)**2 >= 4 * m * (1 - ka)]     # kappa <= gamma, from the identity
claim('m >= 1 and m >= kappa for kappa <= gamma', [al > 0, ga > 0, ka >= 0, ga * (al + ka) == al + ga, ka <= ga],
      [al + ga >= 1, al + ga >= ka, ka <= 1])
claim('sqrt m >= 1 + b0', [S > 0, b >= 0, b <= 1, S**2 >= 1 - b**2, (S**2 - 1 + b**2)**2 >= 4 * S**2 * b**2], S >= 1 + b)
claim('m + kappa >= 2, (m+kappa+delta)^2 >= 4(m+delta)', low, [m + ka >= 2, (m + ka + de)**2 >= 4 * (m + de)])
claim('kappa <= nu: p0 <= 1/4 + nu/16', [de > 0, de <= Q(1, 6), nu >= 0, nu <= 1, b >= 0, b <= 1, 1 - b**2 <= nu, S >= 1 + b],
      4 * b**2 * nu * 4 <= nu * 4 * (1 + b)**2)
claim('kappa <= nu: b m <= b0^2 (m+delta+nu)', low + [ka <= nu], (1 - ka) * m + (nu - ka) * (nu + de) <= (1 - ka) * (m + de + nu))
claim('kappa <= nu: t < 4/3, p0 t < 1/3, p0 t^2 < 4/9', L_ + [t > 0, n * de == nu * t, n + t < 1 + 2 * de + nu],
      [t < Q(4, 3), (Q(1, 4) + nu / 16) * t < Q(1, 3), (Q(1, 4) + nu / 16) * t**2 < Q(4, 9), n + t < Q(7, 3)])
claim('nu < kappa: (kappa-nu)/m <= w', [b >= 0, b <= 1, nu >= 0, nu < 1 - b**2, m >= (1 + b)**2], (1 - b**2 - nu) * (1 + b) <= (1 - b) * m)
claim('nu < kappa: t and n + t', L_ + [b >= 0, b <= 1, t > 0, n * de == nu * t, n + t < 1 + de + (nu + de) * (2 - b)],
      [6 * t < 9 - b, t < Q(3, 2), n + t < Q(7, 2)])
claim('nu < kappa: p0 t, p0 t^2', [b >= 0, b <= 1], [b**2 * (9 - b) <= 8, b**2 * (9 - b)**2 <= 64])
hi = L_ + [al > 0, ga > 0, ka > ga, ga * (al + ka) == al + ga]
claim('kappa > gamma: kappa > 1, denominator of c2 > 0', hi, [ka > 1, (ka - nu) * (al + ga + nu + de) - al * (ka - ga) > 0])
claim('kappa > gamma: n + t < 7', hi + [de + nu <= 4 * ga, (n - 1 - de - (nu + de)) * (al + ga) < (nu + de) * (ka - nu)], n < 7)   # n = n + t here

# ---- step 3, general facts ------------------------------------------------------------------------------------------
N = K * K + K * t - p * t * t
base0 = [K >= 1, t > 0, K - 1 + t <= 7, p == 0]
basep = [K >= 1, t > 0, K - 1 + t <= 7, p > 0, p <= Q(1, 3), p * t <= Q(1, 3), p * t * t <= Q(4, 9), t <= Q(3, 2)]
Ph = lambda y: (1 + 2 * y) / (1 + y)**2
claim('Phi >= 3/(4 sqrt s) >= 3/(2(1+s)), s >= 1', [S >= 1], [(1 + 2 * S) * 4 * S >= 3 * (1 + S)**2, 1 + S * S >= 2 * S])
for nm, B in (('p = 0', base0), ('p > 0', basep)):
    claim(f'{nm}: N >= K(K + 2t/3), N >= K^2', B, [N >= K * (K + 2 * t / 3), N >= K * K])
    claim(f'{nm}: d/dK of N/(1+K) positive, d/dK (L - n) < 0', B,
          [(1 + K)**2 + t + p * t * t - 1 > 0, (1 + K)**2 + t + p * t * t - 1 < 4 * (1 + K)**2])
claim('dL/dp > 0 for s >= 1', [t > 0, t <= Q(3, 2), p >= 0, p * t * t <= Q(4, 9), s >= 1, c == 1 + t - p * t * t],
      16 * s * s * (1 + t / 2)**2 > c * c)

# ---- case a ---------------------------------------------------------------------------------------------------------
claim('a: F(-K) <= -sqrt(s) min(2,c)', [S > 0, S < 1, c > 0], [z3.Or(c < 2, -2 * S + S * S * (2 - c) <= -2 * S), z3.Or(c >= 2, -2 * S + S * S * (2 - c) <= -c * S)])
eq0 = [s > 0, s < 1, s * (1 + K) * (2 * K + t * (1 - s)) == N * (1 - s)]
for nm, B in (('p = 0', base0), ('p > 0', basep)):
    claim(f'a, {nm}: s0 >= 1/5', B + eq0, s >= Q(1, 5))
    claim(f'a, {nm}: c >= 2/(1+t)', B, (1 + K) * K * K * (1 + t) >= 2 * N)
claim('a, t > 4: s0 >= 1/4', base0 + eq0 + [t > 4], s >= Q(1, 4))
claim('a: (A), t <= 4', [S > 0, S < 1, S * S >= Q(1, 5)], S**3 * Q(2, 5) > (1 - S)**4 * (1 + 4 * S + S * S) / 8)
claim('a: (A), t > 4', [S >= Q(1, 2), S < 1], S**3 * Q(1, 4) > (1 - S)**4 * (1 + 4 * S + S * S) / 8)

# ---- one-variable inequalities at K = 1, delta = 1/6 ----------------------------------------------------------------
pieces = [('p = 0', 0 * t, 0, 7), ('p = 1/3', Q(1, 3) + 0 * t, 0, 1), ('pt = 1/3', 1 / (3 * t), 1, Q(4, 3)), ('pt^2 = 4/9', 4 / (9 * t * t), Q(4, 3), Q(3, 2))]
for nm, P, lo, up in pieces:
    rng = [t > 0, t >= lo, t <= up]
    k = {'p = 0': 0 * t, 'p = 1/3': t * t / 3, 'pt = 1/3': t / 3, 'pt^2 = 4/9': Q(4, 9) + 0 * t}[nm]
    h = {'p = 0': 0 * t, 'p = 1/3': t / 3, 'pt = 1/3': Q(1, 3) + 0 * t, 'pt^2 = 4/9': 4 / (9 * t)}[nm]
    M = 1 + t - k                                        # eps = 2t/M
    ep = 2 * t / M
    Lf = lambda x: M / (8 * x) - t / 2 + ep * x * (t / 4 + h)
    claim(f'(B1) {nm}', rng, Lf(z3.RealVal(1)) < Q(3, 4))
    sb = 1 + 1 / (3 * t)
    claim(f'(B2) {nm}', rng + [t >= Q(1, 14)], Lf(sb) < (7 - sb) / 8)
    # (D1), (D2) with Phi itself, S = sqrt(s) kept as a variable: no lower bound for Phi used
    claim(f'(D1) {nm}', rng + [S > 1, (S * S - 1) * 3 * t == 2], t / 2 + ep / 2 * (t / 2 + Q(1, 6)) + ep * h * S * S < t + Ph(S))
    claim(f'(D2) {nm}', rng + [S > 1, (S * S - 1) * 6 * t == 7], t / 4 + 3 * ep / 4 * (t / 4 + Q(1, 6)) + ep * h * S * S < t + Ph(S))
claim('b, t < 1/14: eps sbar <= 0.81', [t > 0, t < Q(1, 14), p >= 0, p <= Q(1, 3)],
      [2 * (t + Q(1, 3)) <= Q(81, 100) * (1 + t - p * t * t), Q(81, 100) * (t / 4 + p * t) < t / 2])
claim('b, t < 1/14: L < Phi', [t > 0, t < Q(1, 14), S >= 1], (1 + t) / (8 * S * S) < 3 / (4 * S))

# ---- case c, reductions ----------------------------------------------------------------------------------------------
claim('c: lower end of v below t/4', [K >= 1, de > 0, de <= Q(1, 6)], 4 * de < K + de)
claim('c: first two terms increase in v', [t > 0, c > 0, c <= 2 * t, v > 0, v <= t / 2, de > 0, de <= Q(1, 6)], t + c * (t - 2 * v - de) >= 2 * t / 3)
claim('c: eps p <= 1/2', basep, p * t * (1 + K) <= N / 2)
claim('c: (sqrt s - 1)/(1 + sqrt s)^2 <= 1/8', [S >= 1], 8 * (S - 1) <= (1 + S)**2)

# ---- controls: must be satisfiable -----------------------------------------------------------------------------------
claim('CONTROL (A) with s0 = 1/6', [S > 0, S < 1, S * S >= Q(1, 6)], S**3 * Q(2, 5) > (1 - S)**4 * (1 + 4 * S + S * S) / 8)
claim('CONTROL p0 t < 1/3 with nu <= 1, delta = 1/2', [nu >= 0, nu <= 1, t > 0, n == 2 * nu * t, n + t < 2 + nu], (Q(1, 4) + nu / 16) * t < Q(1, 3))
claim('CONTROL (B1) with bound 1/2, p = 0', [t > 0, t <= 7], (1 + t) / 8 - t / 2 + 2 * t / (1 + t) * t / 4 < Q(1, 2))


def run(name):
    hyp, neg = C[name]
    sol = z3.Solver()
    sol.set('timeout', 60000)
    sol.add(*hyp, neg)
    t0 = time.time()
    res = str(sol.check())
    if res != 'unsat' and not name.startswith('CONTROL'):
        res += ' ' + (str(sol.model()) if res == 'sat' else sol.reason_unknown())
    vac = z3.Solver()
    vac.set('timeout', 10000)
    vac.add(*hyp)
    return name, res, str(vac.check()), time.time() - t0


if __name__ == '__main__':
    bad = 0
    with Pool(4) as pool:
        for name, res, vac, sec in pool.imap(run, list(C)):
            good = res.startswith('sat') if name.startswith('CONTROL') else res == 'unsat'
            bad += (not good) or vac != 'sat'
            print('ok    ' if good else 'OPEN  ', f'{name}: negation {res}, hypotheses {vac}')
    print(len(C), 'claims,', bad, 'not settled')
    sys.exit(bool(bad))
