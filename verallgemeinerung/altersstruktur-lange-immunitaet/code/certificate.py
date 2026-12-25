"""Rigorous check (Arb ball arithmetic): the examples in steps.py have R0 > 1 and an eigenvalue
with positive real part.  Interval Newton: if N(D) = z0 - G(z0)/G'(D) lies inside the disc D,
then G has exactly one zero in D, and it lies in N(D).  G(z) = int H j - int H i.
Also bounds every possible steady state pressure, for the uniqueness argument in BEWEIS.md."""
from fractions import Fraction as Fr
from flint import acb, acb_mat, arb, ctx
from steps import EXAMPLES, example, eigenvalue

ctx.prec = 200
EXACT = {k: tuple([Fr(x).limit_denominator(1000) for x in v] if isinstance(v, list)
                  else Fr(v).limit_denominator(1000) for v in e) for k, e in EXAMPLES.items()}


def A(q):
    return arb(q.numerator) / arb(q.denominator)


def solve(z, ex, deriv=False):
    """State s,i,r,p,j,rho,int H i,int H j and optionally the z-derivatives of p,j,rho,int H j."""
    d, b, H, w, g, J = ex
    n = 12 if deriv else 8
    y = acb_mat(n, 1)
    y[0, 0] = 1
    for D, bk, h in zip(d, b, H):
        l, W, G, h = A(J * bk), A(w), A(g), A(h)
        M = acb_mat(n, n)
        M[0, 0], M[0, 2] = -l, W
        M[1, 0], M[1, 1] = l, -G
        M[2, 1], M[2, 2] = G, -W
        M[3, 0], M[3, 3], M[3, 5] = l, -l - z, -W
        M[4, 0], M[4, 3], M[4, 4] = l, -l, -G - z
        M[5, 4], M[5, 5] = G, -W - z
        M[6, 1] = M[7, 4] = h
        if deriv:
            M[8, 3], M[8, 8], M[8, 10] = -1, -l - z, -W
            M[9, 4], M[9, 8], M[9, 9] = -1, -l, -G - z
            M[10, 5], M[10, 9], M[10, 10] = -1, G, -W - z
            M[11, 9] = h
        y = (M * acb(A(D))).exp() * y
    return y


def r0_and_scale(ex):
    d, b, H, w, g, J = ex
    y = acb_mat(3, 1)          # 1, i0, int H i0
    y[0, 0] = 1
    for D, bk, h in zip(d, b, H):
        M = acb_mat(3, 3)
        M[1, 0], M[1, 1], M[2, 1] = A(J * bk), -A(g), A(h)
        y = (M * acb(A(D))).exp() * y
    I = solve(acb(0), ex)[6, 0]
    return (y[2, 0] / I).real, (A(J) / I).real


for name, ex in EXACT.items():
    d, b, H, w, g, J = ex
    print(name, "d =", *d, "| b =", *b, "| H =", *H, "| w =", w, "g =", g, "J* =", J)
    R0, c = r0_and_scale(ex)
    guess, ok = eigenvalue({"M10": .06 + 1.6j, "M5": .05 + 2.1j, "M2": .25 + 3.2j}[name], *example(name))
    z0 = acb(guess.real, guess.imag)
    disc = acb(arb(guess.real, 1e-8), arb(guess.imag, 1e-8))
    y0 = solve(z0, ex)
    N = z0 - (y0[7, 0] - y0[6, 0]) / solve(disc, ex, True)[11, 0]
    inside = disc.contains_interior(N)
    # every steady state has int_0^a g i <= 1 + w a; H <= 1 beyond the second step
    Jmax = c * A((1 + w * sum(d) + (max(H) - 1) * (1 + w * (d[0] + d[1]))) / g)
    lhs, rhs = Jmax * A(max(b)), (A(g).sqrt() - A(w).sqrt()) ** 2
    print("  R0 =", R0.str(12), "  R0 > 1:", bool(R0 > 1), "  scale of h:", c.str(12))
    print("  eigenvalue in", N.str(15), "  Newton inside:", inside, "  Re > 0:", bool(N.real > 0))
    print("  every steady state has J max b <=", lhs.str(6), "<=", rhs.str(6), bool(lhs <= rhs))
