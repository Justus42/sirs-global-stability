"""Reviewer check of pull request 388, section 2, with ball arithmetic (python-flint / Arb), independent of
the author's mpmath script.  Everything printed as "proved" is a rigorous enclosure.

Law: zeta = I + D, I ~ Exp(c), D >= 0 with risk h on [0,1] and eta < h afterwards (risk never increases).
A. E sin(w zeta) < 0, from the closed form and again by rigorous integration of the density of D.
B. The inequality (*)  <J/S> exp<ln S> >= <J>  fails for an explicit J(t) = m (1 + a cos wt), S = 1 - P*J:
   all three means have closed forms.  This needs neither Satz 2 nor any wave.
"""
from flint import acb, arb, ctx, fmpq

ctx.prec = 200
Q = lambda p, q=1: arb(fmpq(p, q))
I = acb(0, 1)


def check(c, h, eta, w, frac, a):
    print(f"c={float(c):.6g} h={float(h):.6g} eta={float(eta):.6g} w={float(w):.6g}")
    T = 1 / c + (1 - (-h).exp()) / h + (-h).exp() / eta
    # E exp(iwD): closed form
    s = acb(h, -w)
    eD = h * (1 - (-s).exp()) / s + (-s).exp() * eta / acb(eta, -w)
    # the same by integrating the density; tail beyond L is at most P(D > L)
    L = 1 + 60 / eta
    f1 = lambda x, _: h * ((I * w - h) * x).exp()
    f2 = lambda x, _: eta * (-h).exp() * (-eta * (x - 1)).exp() * (I * w * x).exp()
    num = acb.integral(f1, 0, 1)
    steps = 60
    for k in range(steps):
        num += acb.integral(f2, 1 + (L - 1) * k / steps, 1 + (L - 1) * (k + 1) / steps)
    tail = ((-h).exp() * arb(-60).exp()).upper()
    num += acb(arb(0, tail), arb(0, tail))
    assert eD.overlaps(num)
    eZ = eD * c / acb(c, -w)
    print("  E zeta =", T.str(12), "  E cos(wD) =", eD.real.str(12))
    print("  proved: E sin(w zeta) =", eZ.imag.str(15), "< 0:", bool(eZ.imag < 0))
    print("  by integration:         ", (num * c / acb(c, -w)).imag.str(15))
    P = (1 - eZ.conjugate()) / (I * w)               # transform of the survival function at iw
    bound = 1 + 2 * T * (-P.real) / (P.real**2 + P.imag**2)
    print("  bound for R0 in Satz 2:", bound.str(10))
    F = frac * (bound - 1) / T                       # m / s, the force of infection
    m = F / (1 + F * T)
    s0, B = 1 - m * T, m * a * abs(P)                # S = s0 - B cos(psi), psi = wt + arg P
    assert bool(s0 - B > 0) and bool(s0 + B < 1) and bool(a < 1)
    r = (s0**2 - B**2).sqrt()
    inv, cosinv = 1 / r, (s0 / r - 1) / B            # <1/S>, <cos(psi)/S>
    lhs = m * (inv + a * (P.real / abs(P)) * cosinv) * (s0 + r) / 2      # exp<ln S> = (s0 + r)/2
    d = lhs / m - 1
    print(f"  J = m(1+{a.str(3)} cos wt), m =", m.str(8), " S in", (s0 - B).str(8), (s0 + B).str(8))
    print("  proved: <J/S>exp<ln S>/<J> - 1 =", d.str(12), "< 0:", bool(d < 0))


check(Q(1, 4), Q(1, 2), Q(1, 20), Q(9, 2), Q(1, 2), Q(1, 2))
check(Q(389, 200), Q(689, 2000), Q(1, 100), Q(51, 10), Q(1, 2), Q(1, 2))
print("control, constant risk (eta = h, ordinary SIRS): sign must be > 0")
c, h, w = Q(1, 4), Q(1, 2), Q(9, 2)
print("  E sin(w zeta) =", (c / acb(c, -w) * h / acb(h, -w)).imag.str(12))

print("C. Equilibrium unstable for lambda(t) = R0 rho exp(-rho t): zero of (1 + F* P^(z))(rho + z) - rho, interval Newton")


def unstable(c, h, eta, rho, R0, z0):
    from flint import acb_series as ser
    T = 1 / c + (1 - (-h).exp()) / h + (-h).exp() / eta
    F = (R0 - 1) / T

    def g(z):                                    # value and derivative, z a ball
        ctx.cap = 2
        x = ser([z, 1])
        q = (-(x + h)).exp()
        f = c / (x + c) * (h * (1 - q) / (x + h) + q * eta / (x + eta))
        r = (1 + F * (1 - f) / x) * (x + rho) - rho
        return r[0], r[1]
    m = acb(z0)
    for _ in range(8):
        v, d = g(m)
        m = (m - v / d).mid()
    rad = arb(0, 1e-12)
    box = m + acb(rad, rad)
    new = m - g(m)[0] / g(box)[1]
    ok = box.contains_interior(new) if hasattr(box, "contains_interior") else box.contains(new)
    print(f"  rho={rho.str(5)} R0={R0.str(5)}: zero z = {new.str(12)}  proved, Re z > 0: {bool(ok) and bool(new.real > 0)}")


unstable(Q(389, 200), Q(689, 2000), Q(1, 100), Q(2000), Q(2), 0.00834 + 5.309j)
unstable(Q(1, 4), Q(1, 2), Q(1, 20), Q(10000), Q(21, 20), 0.00212 + 5.444j)
