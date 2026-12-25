"""Two identical cities, lifelong immunity: rigorous enclosures (Arb balls, python-flint).

Model (BEWEIS.md, section 6), time in years: life span 75, b = 1, w = 0, nobody dies before 75, and
    lambda_A = co * int_0^75 i_A da + cx * int_40^75 i_B da,   lambda_B with A and B exchanged.
Example 1: g = 6 (two months), co = 23/100, cx = 24/5.   Example 2: g = 26 (two weeks), co = 4/5, cx = 11.
Every number printed as an interval is a proved enclosure.
  1. three equilibria: one symmetric, and a pair (u, v), (v, u) with u > v (Krawczyk test);
  2. the symmetric one has a characteristic root z > 0;
  3. the characteristic function of (u, v) has no zero with Re z >= -1/1000 (argument principle).
"""
from multiprocessing import get_context
from flint import acb, arb, ctx, fmpq

ctx.prec = 80
OM, A1 = arb(75), arb(40)
EXAMPLES = ((arb(6), arb(23) / 100, arb(24) / 5, 0.0750, (0.175, 0.036)), (arb(26), arb(4) / 5, arb(11), 0.0620, (0.12, 0.03)))
G, CO, CX, GUESS, PAIR = EXAMPLES[0]
EPS = arb(1) / 1000
WIN = ((arb(0), OM), (A1, OM))


def E(q, win):                       # int e^{-qa} da over the window
    return ((-q * win[0]).exp() - (-q * win[1]).exp()) / q


def F(J, win):                       # number infected in the window at constant pressure J
    return J * (E(J, win) - E(G, win)) / (G - J)


def dE(q, win):
    a, b = win
    return (-a * (-q * a).exp() + b * (-q * b).exp()) / q - E(q, win) / q


def dF(J, win):
    d = E(J, win) - E(G, win)
    return d / (G - J) + J * dE(J, win) / (G - J) + J * d / (G - J)**2


def R(z, J, win):                    # response of that number to J + e^{zt}
    k, q = z + G, z + J
    Ek = E(k, win)
    c = J / z
    return (1 - c) * (E(acb(J), win) - Ek) / (k - J) + c * (E(q, win) - Ek) / (G - J)


def D(z, x, y):
    return ((1 - CO * R(z, x, WIN[0])) * (1 - CO * R(z, y, WIN[0]))
            - CX**2 * R(z, x, WIN[1]) * R(z, y, WIN[1]))


def ball(m, r):
    return arb(m, r)


def krawczyk(x, y, rad):
    """Unique zero of H(x,y) = (x - co Fo(x) - cx Fx(y), y - co Fo(y) - cx Fx(x)) in the box."""
    H = lambda a, b: (a - CO * F(a, WIN[0]) - CX * F(b, WIN[1]), b - CO * F(b, WIN[0]) - CX * F(a, WIN[1]))
    jac = lambda a, b: (1 - CO * dF(a, WIN[0]), -CX * dF(b, WIN[1]), -CX * dF(a, WIN[1]), 1 - CO * dF(b, WIN[0]))
    a, b, c, d = (arb(float(v.mid())) for v in jac(x, y))
    det = a * d - b * c
    inv = (d / det, -b / det, -c / det, a / det)
    h = H(x, y)
    X, Y = ball(x, rad), ball(y, rad)
    e, f, g, i = jac(X, Y)
    M = (1 - inv[0] * e - inv[1] * g, -inv[0] * f - inv[1] * i, -inv[2] * e - inv[3] * g, 1 - inv[2] * f - inv[3] * i)
    dx = ball(0, rad)
    nx = x - (inv[0] * h[0] + inv[1] * h[1]) + (M[0] + M[1]) * dx
    ny = y - (inv[2] * h[0] + inv[3] * h[1]) + (M[2] + M[3]) * dx
    assert X.contains_interior(nx) and Y.contains_interior(ny), "Krawczyk test failed"
    return nx, ny


def newton(x, y):
    for _ in range(400):
        fx = float((CO * F(arb(x), WIN[0]) + CX * F(arb(y), WIN[1])).mid())
        fy = float((CO * F(arb(y), WIN[0]) + CX * F(arb(x), WIN[1])).mid())
        x, y = x * (fx / x)**0.3, y * (fy / y)**0.3
    return x, y


def segment(job):
    """Change of arg D along z = -eps + i t, t in [t0, t1] (units 1/64), as a sum of enclosed pieces."""
    t0, t1, u, v = job
    x, y = ball(u, 1e-12), ball(v, 1e-12)
    total, count = arb(0), 0
    todo = [(fmpq(t0, 64), fmpq(t1, 64))]
    while todo:
        a, b = todo.pop()
        mid, rad = (a + b) / 2, (b - a) / 2
        z = acb(-EPS, arb(mid) + arb(0, float(rad) * (1 + 1e-9) + 1e-300))
        box = D(z, x, y)
        count += 1
        if box.contains(0) or not box.is_finite():
            assert float(rad) > 1e-9, "no separation from 0"
            todo += [(mid, b), (a, mid)]
            continue
        # the ball box is convex and avoids 0, so the change of the argument is the principal one
        q = D(acb(-EPS, arb(b)), x, y) / D(acb(-EPS, arb(a)), x, y)
        total += q.arg()
    return float(total.mid()), float(total.rad()) + 1e-12, count   # plain floats, rounding covered by 1e-12


def zeros(u, v, Y):
    cuts = [0, 8, 16, 32, 64, 128, 256] + [512 * k for k in range(1, Y * 64 // 512 + 2)]
    with get_context("fork").Pool(4) as pool:
        parts = pool.map(segment, [(a, b, u, v) for a, b in zip(cuts, cuts[1:])], chunksize=1)
    total = sum((arb(p[0], p[1]) for p in parts), arb(0))
    top = arb(cuts[-1]) / 64
    end = D(acb(-EPS, top), ball(u, 1e-12), ball(v, 1e-12)).arg()
    # D(conj z) = conj D(z).  Down the line: -2 total.  Back along the far arc, where |D - 1| < 1: 2 end.
    n = (-2 * total + 2 * end) / (2 * arb.pi())
    k = round(float(n.mid()))
    assert abs(float(n.mid()) - k) + float(n.rad()) < 0.01
    return k


def main():
    s = newton(GUESS, GUESS)[0]
    X, _ = krawczyk(arb(s), arb(s), 1e-9)
    u, v = newton(*PAIR)
    U, V = krawczyk(arb(u), arb(v), 1e-9)
    print("symmetric equilibrium   J =", X)
    print("asymmetric equilibrium  J_A =", U, "  J_B =", V, "  and its mirror image")
    r0 = CO * (OM / G - E(arb(0) + G, WIN[0]) / G) + CX * ((OM - A1) / G - E(G, WIN[1]) / G)
    print("R0 =", r0)
    for name, J in (("symmetric", X), ("high city", U), ("low city", V)):
        o, c = CO * F(J, WIN[0]), CX * F(J, WIN[1])
        print(f"  {name}: sends {o} to itself and {c} to the other city")
    anti = lambda z: 1 - CO * R(acb(z), X, WIN[0]).real + CX * R(acb(z), X, WIN[1]).real
    lo, hi = anti(arb(1) / 10**6), anti(arb(10))
    assert lo < 0 < hi
    print("antisymmetric characteristic function at z = 1e-6:", lo, "  at z = 10:", hi, " -> root z > 0")

    # |z| >= Y, Re z >= -eps:  |R| <= length * 2 e^{eps om} ((1 + J/|z|)/|z| + (J/|z|)/(G - J))
    Y = 1500
    big = lambda J, win: (win[1] - win[0]) * 2 * (EPS * OM).exp() * ((1 + J / Y) / Y + J / Y / (G - J))
    far = ((1 + CO * big(U, WIN[0])) * (1 + CO * big(V, WIN[0])) - 1 + CX**2 * big(U, WIN[1]) * big(V, WIN[1]))
    print("bound for |D - 1| when |z| >= 1500:", far)
    assert far < 1
    u, v = float(U.mid()), float(V.mid())
    assert ball(u, 1e-12).contains(U) and ball(v, 1e-12).contains(V)
    print("zeros with Re z >= -1/1000, (u, v):", zeros(u, v, Y), "  -> linearly stable, and so is (v, u)")
    m = float(X.mid())
    print("the same for the symmetric state (control, must be >= 1):", zeros(m, m, Y))


if __name__ == "__main__":
    for n, ex in enumerate(EXAMPLES):
        G, CO, CX, GUESS, PAIR = ex          # worker processes are forked later and inherit these
        print(f"--- example {n + 1}: g = {G}, co = {CO}, cx = {CX}")
        main()
