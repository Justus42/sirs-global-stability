"""Machine proofs (z3, exact real arithmetic) of the inequalities in SATZ.md, sections 1 and 4 to 6, and of the coverage claim.

prove(name, assumptions, claim): "assumptions and not claim" has no solution over the reals.
control(...): with one assumption dropped a solution must exist, so an empty set of assumptions would be noticed.
"""
import sys
import time

from z3 import And, Not, Or, Reals, Solver, sat, unsat

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 60
al, ka, ga, de, nu, mu = Reals('al ka ga de nu mu')
g, rho, P, t, X, m0, m1, G, th, eps, k, w, N, v, T, ys, b0 = Reals('g rho P t X m0 m1 G th eps k w N v T ys b0')
failed = []


def run(assume, claim):
    s = Solver()
    s.set('timeout', LIMIT * 1000)
    s.add(*assume)
    s.add(Not(claim) if claim is not False else True)
    t0 = time.time()
    return s.check(), time.time() - t0


def prove(name, assume, claim):
    r, dt = run(assume, claim)
    if run(assume, False)[0] != sat:                      # the assumptions themselves must be satisfiable
        r = 'empty assumptions'
    print(f'{"proved " if r == unsat else "NOT PROVED (" + str(r) + ")"}  {name}  [{dt:.1f} s]', flush=True)
    if r != unsat:
        failed.append(name)


def control(name, assume, claim):
    r, _ = run(assume, claim)
    print(f'{"control ok " if r == sat else "CONTROL FAILED (" + str(r) + ")"}  {name}', flush=True)
    if r != sat:
        failed.append(name)


# --- coverage of kappa >= gamma, original rates with births -------------------------------------------------------------
base = [al > 0, de > 0, ga >= 0, ka >= 0, nu >= 0, mu >= 0, ga + mu > 0]
Gam_le = (nu + mu) * (al + ga + mu) >= (ga + mu) * (al + ka + mu)                       # nu + mu >= Gamma
sat1 = Or(Gam_le, (ga - nu) * (al + ka - nu) <= de * (ka - nu))
pr56 = Or(ka == ga, And(nu < ga, ga < ka, de * (ka - nu) < (ga - nu) * (al + ka - nu)))
prove('kappa >= gamma: theorem 1 or the exact conditions of pull request 56, A and B', base + [ka >= ga], Or(sat1, pr56))
control('without kappa >= gamma something is left', base, Or(sat1, pr56))
control('theorem 1 alone does not cover kappa >= gamma', base + [ka >= ga], sat1)
control('pull request 56 alone does not cover kappa >= gamma', base + [ka >= ga], pr56)

# --- units Gamma = 1 -----------------------------------------------------------------------------------------------------
m = al + ga
unit = [al > 0, ga > 0, de > 0, nu >= 0, ka >= 0, ga * (al + ka) == m]
e0, D0, A = m + ka + de, m * (1 + de), nu + de
f = m + ka - 1
c1 = -(nu - 1) * ((ka - 1) * (1 + de) + f * f) - (ka - 1) * e0 * (1 + de)               # (1 + delta) c1
b2 = m * (1 - nu) - (ka - nu) * A                                                       # (1 + delta) b2
NN = nu * (f * f - (1 - ka) * (1 + de)) + ka * e0 * (1 + de) - m * (1 - 2 * w) * (1 + de)   # (1 + delta) (N)
prove('kappa >= gamma iff kappa >= 1', unit, (ka >= ga) == (ka >= 1))
prove('Lemma 1 (i): c1 <= 0 for kappa >= 1, nu >= 1', unit + [ka >= 1, nu >= 1], c1 <= 0)
prove('Lemma 1 (i): c1 <= 0 is condition (c)', unit, (c1 <= 0) == ((1 - ka) * (1 + de) * (m + ka + de + nu - 1) <= (nu - 1) * f * f))
prove('Lemma 1 (ii): e0 (kappa - nu) >= m (1 - nu)', unit + [ka >= 1, nu < 1], e0 * (ka - nu) >= m * (1 - nu))
prove('Lemma 1 (iii): b2 <= 0 is (gamma-nu)(alpha+kappa-nu) <= delta(kappa-nu)', unit,
      (b2 <= 0) == ((ga - nu) * (al + ka - nu) <= de * (ka - nu)))
prove('m >= 1 and m >= 4 (1 - kappa) for kappa < 1', unit + [ka < 1], And(m >= 1, m >= 4 * (1 - ka)))
prove('Lemma 1 (iv): mu1 <= delta (1 - kappa)/e0', [m0 >= 1, de > 0, ka >= 0, ka < 1, nu >= 1],      # m0 stands for m
      (lambda e: (1 + de) * (nu - 1 + e) <= (nu + de) * e)(m0 + ka + de))
# (N) for 0.3 <= nu <= 4 (m + kappa); kappa = 1 - b0^2, m >= (1 + b0)^2, w = sqrt(nu)
prove('(N) for 0.3 <= nu <= 4 (m + kappa), kappa < 1',
      [b0 > 0, b0 <= 1, m0 >= (1 + b0)**2, w > 0, 10 * w * w >= 3, w * w <= 4 * (m0 + 1 - b0 * b0)],
      b0 * b0 * w * w - 2 * m0 * w + m0 - (1 - b0 * b0) * (m0 + 1 - b0 * b0) <= 0)

# --- (5) for every row of the table; G = sqrt(R0) > 1 -------------------------------------------------------------------
five_mu = lambda M: And(M * (G + 1) <= 2, 4 * (1 - M) * A >= nu)
r5 = [de > 0, nu >= 0, G > 1]
prove('(5) row 2: mu = delta (1-nu)/A', r5 + [nu < 1, m1 * A == de * (1 - nu), m1 * (G + 1) <= 2], And(five_mu(m1), m1 * A <= de))
prove('(5) row 3: P >= 4 theta', r5 + [nu < 1, m1 * A == de * (1 - nu), m1 * (G + 1) > 2], (G * G - 1) * A >= 4 * nu)
prove('(5) row 4 (a)', r5 + [m1 * A == de, (G - 1) * de <= 2 * nu], five_mu(m1))
prove('(5) row 4 (b), nu >= m + kappa', r5 + [k > 0, nu >= k, m1 * A == de, (G - 1) * de <= 2 * k], five_mu(m1))
prove('(5) row 5 (b), 1 <= nu < m + kappa', r5 + [k >= 1, nu < k, m1 > 0, m1 * (k + de) <= de, (G - 1) * de <= 2 * k], five_mu(m1))

# --- (6), nobody infected ------------------------------------------------------------------------------------------------
P_ = G * G - 1
dom = [G > 1, g >= 0, g <= G]
prove('(6) E1 <= 0', dom + [m1 >= 0, m1 * (G + 1) <= 2], 2 - m1 * (g + 1) >= 0)
prove('(6) E0 <= 0', dom + [m0 >= 0, m0 <= 1], P_ + 2 * (g + 1) - m0 * (g + 1)**2 >= 0)

# --- nobody immune: E1 <= 0 at M = T, with v bounded as in the text ------------------------------------------------------
# th = nu/A in [0, 1), X as in the text, N T >= X (g+1)^2, v >= T for rho >= 1, v >= T rho for rho <= 1
u = g * g - 1
xx = [G > 1, g > 0, g <= G, g != 1, th >= 0, th < 1, X * P_ == P_ - (1 - th) * u + th, rho > 0, X > 0]
beta = (g + 1)**2 * (1 - m1) - th * g * g                                                 # P beta
mu_ok = [m1 >= 0, m1 * (G + 1) <= 2, 4 * (1 - m1) >= th]
prove('(7) E0 <= 0: 1 - mu0 >= theta', [g > 0, th >= 0, m0 <= 1 - th], (g + 1)**2 * (1 - m0) - th * g * g >= 0)
prove('Lemma 2, g > 1', xx + mu_ok + [g > 1], P_ - beta <= X * P_)
prove('Lemma 2, g < 1', xx + [m1 <= 1, g < 1], P_ - beta <= X * P_)
control('Lemma 2 fails for mu = 1, g > 1', xx + [m1 == 1, g > 1], P_ - beta <= X * P_)
prove('g < 1: beta >= 0', xx + mu_ok + [g < 1], beta >= 0)
# K (g-1)^2 rho >= [ X vfac (g+1)^2 + bb - 1 ] (g-1)^2 rho + (g rho - 1)^2, bb = beta/P with 1 - bb <= X from Lemma 2
bb, p = Reals('bb p')
Kr = lambda vf: (X * vf * (g + 1)**2 + bb - 1) * (g - 1)**2 * rho + (g * rho - 1)**2
gen = [g > 0, g != 1, X > 0, 1 - bb <= X, rho > 0]
prove('K > 0: g > 1, rho >= 1', gen + [g > 1, rho >= 1], Kr(1) > 0)
prove('K > 0: g < 1, rho >= 1', gen + [g < 1, rho >= 1], Kr(1) > 0)
prove('K > 0: g < 1, rho < 1', gen + [g < 1, rho < 1, bb >= 0], Kr(rho) > 0)
prove('X (g-1)^2 < (g-1)^2 + 1 for g > 1', xx + [g > 1], X * (g - 1)**2 < (g - 1)**2 + 1)
prove('K > 0: g > 1, rho < 1', gen + [g > 1, rho < 1, X * (g - 1)**2 < (g - 1)**2 + 1], Kr(rho) > 0)
control('K > 0 needs the bound on X', gen + [g > 1, rho < 1], Kr(rho) > 0)

# type (*): P >= 4 theta, mu = 0.  Extra term delta |Z0| u (v - T) with delta |Z0| T = (1 - nu) X <= X
prove('type (*): X <= 5/4 for g > 1', xx + [g > 1, P_ >= 4 * th], 4 * X <= 5)
# g > 1, rho > 1: v = T (1 + eps), 0 <= eps <= rho - 1; L increases in rho, so rho = 1 + eps is the worst case
prove('L increases in rho for g rho >= 1', [g > 1, eps >= 0, rho >= 1 + eps],
      (g * rho - 1)**2 * (1 + eps) >= (g * (1 + eps) - 1)**2 * rho)
prove('type (*): g > 1, rho > 1', [g > 1, X > 0, 4 * X <= 5, eps >= 0, bb >= 0],
      ((X * (1 + eps) * (g + 1)**2 + bb - 1) * (g - 1)**2) * (1 + eps) + (g * (1 + eps) - 1)**2 > X * u * eps * (1 + eps))
control('type (*): g > 1, rho > 1 needs a bound on X', [g > 1, X > 0, eps >= 0, bb >= 0],
        ((X * (1 + eps) * (g + 1)**2 + bb - 1) * (g - 1)**2) * (1 + eps) + (g * (1 + eps) - 1)**2 > X * u * eps * (1 + eps))
# g < 1, rho = 1 - eps, T - v <= T eps, v N >= (1 - eps) X (1+g)^2; p = 1/P, X and beta written out (mu = 0), 4 theta p <= 1
Xp = 1 + p * ((1 - th) * (1 - g * g) + th)
bp = p * ((1 + g)**2 - th * g * g)
prove('type (*): g < 1, rho < 1', [g > 0, g < 1, eps > 0, eps < 1, th >= 0, th < 1, p > 0, 4 * th * p <= 1],
      (((1 - eps) * Xp * (1 + g)**2 + bp - 1) * (1 - g)**2) * (1 - eps) + (1 - g * (1 - eps))**2 > Xp * (1 - g * g) * eps * (1 - eps))
control('type (*): g < 1, rho < 1 needs P >= 4 theta', [g > 0, g < 1, eps > 0, eps < 1, th >= 0, th < 1, p > 0],
        (((1 - eps) * Xp * (1 + g)**2 + bp - 1) * (1 - g)**2) * (1 - eps) + (1 - g * (1 - eps))**2 > Xp * (1 - g * g) * eps * (1 - eps))

print('ALL PROVED' if not failed else 'OPEN: ' + '; '.join(failed))
