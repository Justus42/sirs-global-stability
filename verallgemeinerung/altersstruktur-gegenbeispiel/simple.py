"""The simple example of BEWEIS.md, evaluated with Arb balls (every printed sign is proved).

Ages 0..27, four phases (b, g, w):
  [0,20) (1,10,0)   [20,21) (2000,0,0)   [21,22) (1,0,10)   [22,27) (1,10,0)
Only ages in [24,27) transmit.  Part 1 checks the pointwise bounds of the lemma by a route that
does not use the closed formulas (matrix exponentials and small age steps).
Part 2 encloses the equilibria for one concrete choice of all rates of Okuwa, Inaba, Kuniya 2019,
Part 3 for one of Djaoue et al. 2026 (with a different death rate, as that paper requires).
"""
from flint import arb, arb_mat, fmpq
from cohort import Cohort, bisect, q

PHASES = [(20, 1, 10, 0), (1, 2000, 0, 0), (1, 1, 0, 10), (2, 1, 10, 0)]   # up to age 24
LAST = (1, 10, 0)


def expA(J, b, g, w, L):
    """exp(L*A); J is an exact rational, L a rational or a ball."""
    e = [-J * b, fmpq(0), fmpq(w), J * b, fmpq(-g), fmpq(0), fmpq(0), fmpq(g), fmpq(-w)]
    return arb_mat(3, 3, [arb(x) * L for x in e]).exp()


def at24(J):
    v = arb_mat(3, 1, [1, 0, 0])
    for L, b, g, w in PHASES:
        v = expA(J, b, g, w, arb(L)) * v
    return v


def i_over_J(J, pieces=15000):
    """Pairs (lower, upper) covering i(a;J)/J for a in [24,27].

    On an age step of length d: i' >= -10 i and i' <= J s <= J, so
    exp(-10 d) i(a_k) <= i(a) <= i(a_k) + J d.
    """
    J = q(J)
    v = at24(J)
    d = fmpq(3, pieces)
    E, shrink = expA(J, *LAST, arb(d)), arb(-10 * d).exp()
    out = []
    for _ in range(pieces):
        x = v[1, 0] / arb(J)
        out.append((shrink * x, x + arb(d)))
        v = E * v
    return out


def F(J, h0=fmpq(200, 3)):
    """int_24^27 h0 (27-a)/3 i(a;J) da = (h0/3) int C with C(a) = int_24^a i."""
    J = q(J)
    v = at24(J)
    b, g, w = LAST
    M = [[-J * b, 0, w, 0, 0], [J * b, -g, 0, 0, 0], [0, g, -w, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0]]
    E = arb_mat(5, 5, [arb(q(x) if isinstance(x, int) else x) * 3 for r in M for x in r]).exp()
    y = E * arb_mat(5, 1, [v[0, 0], v[1, 0], v[2, 0], 0, 0])
    return arb(h0 / 3) * y[4, 0]


if __name__ == "__main__":
    print("PART 1: i(a;J)/J for all a in [24,27]")
    for J, rel, bound in (("1/10000", ">", "0.08"), ("1/400", "<", "0.0058"), ("1/5", ">", "0.03"), ("8", "<", "0.0058")):
        balls = i_over_J(J)
        B = arb(q(bound))
        ok = all((x > B) if rel == ">" else (y < B) for x, y in balls)
        print(f"  J = {J:8} i/J {rel} {bound}: {'proved' if ok else 'NOT proved'}"
              f"   (range about {min(float(x.mid()) for x, _ in balls):.3g} .. {max(float(y.mid()) for _, y in balls):.3g})")
    print("PART 2: survival 1 up to age 24, then (27-a)/3; total transmission weight 100")
    small = fmpq(1, 10**12)
    print("  R0 = lim F(J)/J, value at J = 1e-12:", (F(small) / arb(small)).str(8, radius=False))
    G = lambda J: F(J) - arb(J)
    pts = ["1/10000", "1/400", "1/5", "8"]
    print("  signs of F(J)-J at", pts, ["+" if G(q(p)) > 0 else "-" if G(q(p)) < 0 else "?" for p in pts])
    for lo, hi in zip(pts, pts[1:]):
        x, y = bisect(G, lo, hi)
        print("  equilibrium J =", arb(x).str(12, radius=False))
    print("PART 3: with mosquitoes (Djaoue et al. 2026), rates b, g, w as above (after age 27 as in the last phase),")
    print("  mu_h = 1/100 at every age, delta = 0, Lambda_h = 100, beta_h = 2/5 on [24,27] and 0 elsewhere, Lambda_v = 100, mu_v = 10")
    # Lambda_h * beta_h = 40; cohort.py includes the survival exp(-a/100)
    C = Cohort([(L, b, g, w, 0) for L, b, g, w in PHASES] + [(3, *LAST, 40)], "1/100")
    print("  R0^2 = V F'(0)/mu_v:", C.F0prime().str(8, radius=False))
    G = lambda J: C.F(J) * arb(10 - J) - 10 * arb(J)
    print("  signs at", pts, ["+" if G(q(p)) > 0 else "-" if G(q(p)) < 0 else "?" for p in pts])
    for lo, hi in zip(pts, pts[1:]):
        x, y = bisect(G, lo, hi)
        print("  equilibrium J = I_v =", arb(x).str(12, radius=False))
