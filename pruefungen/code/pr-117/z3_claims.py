"""Independent proofs of the polynomial inequalities of SATZ.md, sections 4 and 5, with z3 (nonlinear real arithmetic).

Every claim is typed in from the text (not taken from the author's programs).  z3 is asked for a
counterexample over the real numbers; "unsat" means there is none.  Controls must be "sat".
Usage: python3 z3_claims.py NAME SECONDS   |   python3 z3_claims.py list
"""
import sys
from z3 import Reals, Solver, Q, And, Or, Not

C = {}


def claim(f):
    C[f.__name__] = f
    return f


def disc(s_le_1, dmax_ratio=Q(13, 5), only_G=False):
    # P, g = sqrt s, d.  (C2) or (s<1, c>=0, (G)).  d > 0 case: P >= max(1, 2.6 d), d <= 1/2.
    P, g, d = Reals('P g d')
    s, R = g * g, 1 + P
    # multiplied out by hand: Lam = P^2/(R(P-d)), a = 1/P, b = -d/P
    # C2 * 4 s P^2 R (P-d) (g+1)^2:
    c2 = (R * R * (P - d) ** 2 * (g + 1) ** 2 + (1 + d) ** 2 * s * s * P * P * (g + 1) ** 2
          < 2 * (1 - d) * s * P * R * (P - d) * (g + 1) ** 2 + 4 * s * P * P * R * (P - d) * (2 * g + 1))
    hyp = [P >= 1, P >= dmax_ratio * d, d >= 0, 2 * d <= 1, g > 0, s <= R]
    w = 1 - s
    # sum = Lam (A1+B1) = P(2P + w(1-d))/(R(P-d));  c = w - s*sum ; times R(P-d)
    cR = w * R * (P - d) - s * P * (2 * P + w * (1 - d))
    # Lam A1 B1 = (R-s)(P-d+d s)/(R(P-d))
    G = cR * (P + w) + P * (R - s) * (P - d + d * s) - (w + (1 - g) ** 2) * P * R * (P - d) > 0
    if s_le_1:
        ok = And(cR >= 0, G) if only_G else Or(c2, And(cR >= 0, G))
        return hyp + [g < 1, Not(ok)]
    return hyp + [g > 1, Not(c2)]


@claim
def disc_s_below_1(): return disc(True)
@claim
def disc_s_above_1(): return disc(False)
@claim
def control_disc_P_ge_2d(): return disc(False, Q(2, 1))
@claim
def control_disc_only_G(): return disc(True, only_G=True)


@claim
def lemma4():
    e, t = Reals('e t')
    q = (1 + e) * t * (1 - t)
    # q/(1-q) <= 5/13 + (35/52) e (1 - e(1-t)/t), times 52 t (1-q)
    return [e > 0, 3 * e <= 1, t > 0, t < 1, t - e * (1 - t) >= 0,
            Not(52 * t * q <= (20 * t + 35 * e * (t - e * (1 - t))) * (1 - q))]


def Ft(v, w, e, t):   # times e v
    return v * v * (1 - w) + e * e + e * v * (-2 + w - t * w * (1 - e) + v * w * w + 22 * (1 - t) ** 2 * w * w)


@claim
def corner_F1_loss():
    w, e = Reals('w e')
    v = 1 + Q(5, 2) * w
    return [w > 0, w <= 1, e > 0, e <= 1, Not(Ft(v, w, e, 1) - Q(13, 1000) * (1 - e) ** 2 * e * v > 0)]



if __name__ == '__main__':
    if sys.argv[1] == 'list':
        print(' '.join(C)); sys.exit()
    s = Solver(); s.set('timeout', int(sys.argv[2]) * 1000)
    s.add(*C[sys.argv[1]]())
    r = s.check()
    ctrl = sys.argv[1].startswith('control')
    word = {'unsat': 'PROVED (unsat)', 'sat': 'counterexample'}.get(str(r), 'undecided (timeout)')
    print(f"{sys.argv[1]:24s} {word}" + (f'  {s.model()}' if str(r) == 'sat' else '') + ('  [control, must be sat]' if ctrl else ''))
