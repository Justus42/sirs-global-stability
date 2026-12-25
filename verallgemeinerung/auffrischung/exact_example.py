"""Exact check that regular boosters can make the equilibrium unstable although protection is lost
purely at random (exponential, CV 1). Time unit: mean infectious period.
Protection: one stage, mean T. Interval: m equal stages, mean M (CV 1/sqrt(m)). F and M are chosen, R0 follows.
The characteristic polynomial comes from the stage recursion in exact fractions, its zeros are enclosed rigorously."""
from fractions import Fraction as Q
from flint import fmpq, fmpq_poly


def q(x): return fmpq(x.numerator, x.denominator)


def example(T, M, m, F):
    d, b = 1 / Q(T), Q(m) / M
    # equilibrium per restart: p_j protected, s_j susceptible in interval stage j
    p, s, P, S = [], [], Q(0), Q(0)
    for j in range(m):
        P = (Q(1) if j == 0 else b * P) / (d + b)
        S = (b * S + d * P) / (F + b)
        p.append(P); s.append(S)
    SP, SS = sum(p), sum(s)
    R0 = F + (SP + SS) / SS            # mass: y + B (SP + SS) = 1, B SS = 1 / R0, y = F / R0
    B = 1 / (R0 * SS); y = F / R0
    assert y + B * b * (p[-1] + s[-1]) == B and y + B * (SP + SS) == 1
    doses = B * b * (p[-1] + s[-1])
    # linearisation, restarts r and infected y:  s_j = r A_j - y C_j
    z = fmpq_poly([0, 1]); one = fmpq_poly([1])
    P1, R1 = z + q(d + b), z + q(F + b)
    # A_j = a / (P1^j R1^j), C_j = c / R1^j  with polynomials a, c
    a, c = fmpq_poly([0]), fmpq_poly([0])
    sa, sc = fmpq_poly([0]), fmpq_poly([0])       # sums over j on the common denominators
    PR, Rj, bj = P1 * R1, one, Q(1)
    for j in range(m):
        a = q(b) * a * P1 + q(d * bj) * Rj        # numerator over P1^(j+1) R1^(j+1)
        c = q(b) * c + q(R0 * B * s[j]) * Rj
        sa = sa * PR + a; sc = sc * R1 + c
        Rj = Rj * R1; bj *= b
    Pm, Rm = P1 ** m, R1 ** m
    # r (1 - b p_m - b A_m) = y (1 - b C_m),   z y = F sum s   ->  determinant times P1^m R1^2m
    e11 = Pm * Rm - q(b ** m) * Rm - q(b) * a
    e12 = -(Rm - q(b) * c)
    e21 = -q(F) * sa
    e22 = z * Rm + q(F) * sc
    det = e11 * e22 - e12 * e21
    pol, rem = divmod(det, Rm); assert rem == 0
    pol, rem = divmod(pol, z); assert rem == 0      # zero at 0: number of people is constant
    assert pol.degree() == 2 * m
    return R0, y, doses, pol


def zeros_right(pol):
    """Zeros of the exact polynomial, each enclosed in a disc with proven error bounds (Arb, ball arithmetic).
    Returns the enclosures that lie strictly right of the imaginary axis; none may touch the axis."""
    right, count = [], 0
    for ball, mult in pol.numer().complex_roots():
        count += mult
        assert ball.real > 0 or ball.real < 0
        if ball.real > 0: right += [ball] * mult
    assert count == pol.degree()
    return right


if __name__ == "__main__":
    import numpy as np
    from stages import Stages
    print("T M m F | R0, infected, doses per 52 time units | zeros right: enclosed, from the matrix (floating point)")
    for T, M, m, F in ((52, 93, 4, Q(1, 260)), (52, 93, 25, Q(1, 260)), (52, 93, 100, Q(1, 260))):
        R0, y, D, pol = example(T, M, m, F)
        right = zeros_right(pol)
        s = Stages("reset", T, 1, m, DI=1.0); e = s.equilibrium(float(R0), M); ev = s.eigen(e)
        print(T, M, m, F, "|", f"{float(R0):.5f} {100*float(y):.5f}% {52*float(D):.4f} |", len(right), (ev.real > 0).sum(), f"growth {ev.real.max():.6f}, y {100*e['y']:.5f}%", flush=True)
        for r in right: print("   enclosure", r)
