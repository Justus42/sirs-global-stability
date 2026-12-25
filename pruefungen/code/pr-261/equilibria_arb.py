"""Independent check of the numerical examples in PR 261 (age-structured SIRS), ball arithmetic.

Written from the text of BEWEIS.md, sections 1, 4, 7.  Uses matrix exponentials of python-flint
(arb), not the Taylor code of the author.  Rates are rational and piecewise constant in age.
State: (s, i, r, H, s_J, i_J, r_J, H_J) with H = int h i da and _J = d/dJ, so Phi = H/J and
Phi' = (J H_J - H)/J^2 are both enclosed.
"""
from flint import arb, arb_mat, ctx, fmpq

ctx.prec = 700
q = fmpq


def solve(J, stages):
    """stages: list of (b, h, g, w, delta, length); returns the state at the end of life."""
    x = arb_mat(8, 1, [arb(1)] + [arb(0)] * 7)
    for b, h, g, w, de, t in stages:
        lam = J * b
        A = [[q(0)] * 8 for _ in range(8)]
        for o in (0, 4):
            A[o][o] -= lam
            A[o][o + 2] += w
            A[o + 1][o] += lam
            A[o + 1][o + 1] -= g + de
            A[o + 2][o + 1] += g
            A[o + 2][o + 2] -= w
            A[o + 3][o + 1] += h
        A[4][0] -= b
        A[5][0] += b
        x = arb_mat(8, 8, [arb(e * t) for row in A for e in row]).exp() * x
    return [x[k, 0] for k in range(8)]


def phi(J, st):
    return solve(J, st)[3] / arb(J)


def dphi(J, st):
    x = solve(J, st)
    return (arb(J) * x[7] - x[3]) / arb(J) ** 2


def build(b, ln, g, w, de=None):
    n = len(b)
    g, w = (v if isinstance(v, list) else [v] * n for v in (g, w))
    de = de or [q(0)] * n
    return [(q(b[k]), q(int(k == n - 1)), q(g[k]), q(w[k]), q(de[k]), q(ln[k])) for k in range(n)]


def root(st, level, lo, hi, steps=60):
    """Rigorous sign change of Phi - level on [lo, hi]."""
    slo, shi = phi(lo, st) - level, phi(hi, st) - level
    assert (slo > 0 and shi < 0) or (slo < 0 and shi > 0)
    up = bool(slo < 0)
    for _ in range(steps):
        mid = (lo + hi) / 2
        v = phi(mid, st) - level
        if v > 0:
            lo, hi = (lo, mid) if up else (mid, hi)
        elif v < 0:
            lo, hi = (mid, hi) if up else (lo, mid)
        else:
            break
    return lo, hi


EX = {
    "A g/w=10": (build([1, 0, 300, 0, q(1, 2)], [1, 2, q(1, 10), 14, q(1, 100)], q(1), q(1, 10)), q(1, 4), q(3)),
    "B g/w=4": (build([1, 0, 40, 0, q(1, 100)], [1, 2, q(1, 2), 20, q(1, 10)], q(1), q(1, 4)), q(1, 2), q(1)),
    "C g/w=100": (build([q(1, 100), 100, 0, q(1, 1000)], [20, q(1, 10), 12, 1], q(1), q(1, 100)), q(5), q(20)),
    "D disease deaths": (build([q(1, 10), 200, 0, q(1, 10)], [1, q(1, 20), 6, 1],
                               [q(2), q(0), q(0), q(1)], [q(1)] * 4, [q(0), q(0), q(2), q(0)]), q(1), q(4)),
}

if __name__ == "__main__":
    for name, (st, J1, J2) in EX.items():
        p1, p2 = phi(J1, st), phi(J2, st)
        print(f"{name}: Phi({J2})/Phi({J1}) = {(p2 / p1).str(15)}  rises: {bool(p2 > p1)}")
        mid = (p1 + p2) / 2
        # exact rational level strictly between the two values
        level = q(int((mid * 10 ** 40).mid().floor().unique_fmpz()), 10 ** 40)
        assert p1 < arb(level) < p2
        tiny, big = q(1, 10 ** 9), q(10 ** 7)
        r = [root(st, arb(level), tiny, J1), root(st, arb(level), J1, J2), root(st, arb(level), J2, big, 90)]
        print("   three roots of Phi = level, J in", [arb(a).str(8, radius=False) for a, _ in r],
              " R0 = Phi(0+)/level =", (phi(q(1, 10 ** 30), st) / arb(level)).str(8, radius=False))

    # own examples close to the threshold: g = c w, following the construction of theorem B
    print("own examples, w = 1, g = c, J = 1:")
    for c, pause in ((q(21, 10), 90), (q(201, 100), 1200), (q(2), 90), (q(2), 1200), (q(19, 10), 90)):
        ctx.prec = 400 + 8 * pause
        eps = q(1, 1000)
        pre = [(1 / eps, q(0), c, q(1), q(0), eps), (q(0), q(0), c, q(1), q(0), q(1)),
               (20 / eps, q(0), c, q(1), q(0), eps), (q(0), q(0), c, q(1), q(0), q(pause))]
        x = solve(q(1), pre)
        z = (x[4] / x[0]).mid()                       # P/s with P = d s / d ln J > 0
        # rational third pulse close to P/s
        k = 0
        while not z * arb(2) ** k > 1000:
            k += 1
        z3 = q(int((z * arb(2) ** k).floor().unique_fmpz()), 2 ** k)
        ln = z3 / 1000                                # third pulse and the h window are very short
        st = pre + [(z3 / ln, q(0), c, q(1), q(0), ln), (q(0), q(1), c, q(1), q(0), ln)]
        d = dphi(q(1), st) / phi(q(1), st)
        print(f"  c = {c}, pause {pause}: Phi'(1)/Phi(1) = {d.str(6)}  positive: {bool(d > 0)}  negative: {bool(d < 0)}")

    # example D inside the mosquito model of Djaoue et al.: Phi(J) = mu_v / (kappa (V - J))
    ctx.prec = 700
    st, J1, J2 = EX["D disease deaths"]
    V, ratio = q(1000), (phi(J1, st) + phi(J2, st)) / 2 * 1000     # ratio = mu_v / kappa
    f = lambda J: phi(J, st) * arb(V - J) - ratio
    pts = [q(1, 10 ** 9), J1, J2, V - q(1, 10 ** 9)]
    print("D with mosquitoes, V = 1000: signs of Phi(J)(V-J) - mu_v/kappa at 0+, 1, 4, V-:",
          ["+" if f(J) > 0 else "-" if f(J) < 0 else "?" for J in pts])
