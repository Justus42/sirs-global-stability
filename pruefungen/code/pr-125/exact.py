"""Exact checks (fractions) for the review of pull request 125. Letters as in arXiv 2109.05122:
dA, dI recovery, gam loss of immunity, nu vaccination, mu births. No code of the author is used."""
import random
from fractions import Fraction as F


def field(p, s):
    bA, bI, al, dA, dI, gam, nu, mu = p
    S, A, I, R = s
    inf = (bA * A + bI * I) * S
    return (mu - inf - (mu + nu) * S + gam * R, inf - (al + dA + mu) * A, al * A - (dI + mu) * I,
            dA * A + dI * I + nu * S - (gam + mu) * R)


def div(a, b):
    """Division as in Lean: x / 0 = 0."""
    return a / b if b else F(0)


def r0_paper(p):
    bA, bI, al, dA, dI, gam, nu, mu = p
    return (bA + al * bI / (dI + mu)) * div(gam + mu, (al + dA + mu) * (nu + gam + mu))


def r0_lean(p):
    bA, bI, al, dA, dI, gam, nu, mu = p
    x0 = div(gam + mu, gam + mu + nu)
    r = al + dA + mu
    return x0 * (div(bA, r) + div(bI * div(al, r), dI + mu))


def equilibrium(p):
    """Formulas (13) and (14) of the paper."""
    bA, bI, al, dA, dI, gam, nu, mu = p
    r, g = al + dA + mu, dI + mu
    f = bA * g + bI * al
    S = r * g / f
    I = al * g * (mu + nu + gam) * r / (f * ((r + gam) * g + gam * al)) * (r0_paper(p) - 1)
    A = g / al * I
    return S, A, I, 1 - S - A - I


def hurwitz(p, s):
    """Routh-Hurwitz for the 3 x 3 Jacobian of system (3)."""
    bA, bI, al, dA, dI, gam, nu, mu = p
    S, A, I, _ = s
    l = bA * A + bI * I
    J = [[-l - (mu + nu + gam), -bA * S - gam, -bI * S - gam], [l, bA * S - (al + dA + mu), bI * S],
         [F(0), al, -(dI + mu)]]
    a1 = -(J[0][0] + J[1][1] + J[2][2])
    a2 = sum(J[i][i] * J[j][j] - J[i][j] * J[j][i] for i, j in ((0, 1), (0, 2), (1, 2)))
    a3 = -(J[0][0] * (J[1][1] * J[2][2] - J[1][2] * J[2][1]) - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0])
           + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0]))
    return a1 > 0 and a2 > 0 and a3 > 0 and a1 * a2 > a3


def rate(rng, zero=.2):
    if rng.random() < zero:
        return F(0)
    return F(rng.randint(1, 99), rng.randint(1, 99)) * F(10) ** rng.randint(-4, 4)


def main():
    rng = random.Random(125)
    n = above = edge = wrong = 0
    while above < 60000:
        p = [rate(rng) for _ in range(8)]
        p[2] = rate(rng, 0)
        if p[4] + p[7] == 0:
            continue
        n += 1
        assert r0_paper(p) == r0_lean(p)
        if p[5] + p[7] == 0:
            assert r0_lean(p) == 0
            continue
        if p[0] + p[1] == 0:
            continue
        e = equilibrium(p)
        assert sum(e) == 1 and field(p, e) == (0, 0, 0, 0)
        assert (e[1] > 0 and e[2] > 0) == (r0_paper(p) > 1)
        if r0_paper(p) <= 1:
            continue
        above += 1
        assert e[0] > 0 and e[3] >= 0
        # the immune fraction vanishes exactly if nobody ever becomes immune
        assert (e[3] == 0) == (p[3] == p[4] == p[6] == 0)
        edge += e[3] == 0
        assert hurwitz(p, e)
        # control: one wrong letter (dA and dI exchanged) must be noticed
        q = list(p); q[3], q[4] = p[4], p[3]
        wrong += field(q, e) != (0, 0, 0, 0)
    print(f"{n} rates: both R0 agree, equilibrium solves (1); {above} with R0 > 1, all locally stable; "
          f"{edge} with R* = 0; control (dA, dI exchanged) noticed {wrong} times")
    ex = {"fastVaccination": "4 4 1 1 1 1 1 0", "slowVaccination": "10 10 1 2 1 1/10 1/10 1/50",
          "quickFast": "4 4 1 0 2 1 1 0", "quickSlow": "4 4 1 0 2 1 0 1/50", "lifelong": "4 4 1 1/2 2 0 1/100 1/50"}
    for name, t in ex.items():
        p = [F(x) for x in t.split()]
        bA, bI, al, dA, dI, gam, nu, mu = p
        k, g, v = dA + mu, dI + mu, nu + mu
        mean = g * (al + k) / (al + g)
        if gam == 0:
            case = "lifelong"
        elif k >= g:
            fast = mean <= v or (g - v) * (al + k - v) <= gam * (k - v)
            case = "fast" if fast else "slow"
        else:
            case = "quick_fast" if v >= mean else "quick_slow"
        e = equilibrium(p)
        assert field(p, e) == (0, 0, 0, 0) and min(e) > 0 and r0_paper(p) > 1 and bA > dI
        print(f"{name}: R0 = {r0_paper(p)} = {float(r0_paper(p)):.4f}, case {case}, equilibrium",
              [round(float(x), 5) for x in e])


main()
