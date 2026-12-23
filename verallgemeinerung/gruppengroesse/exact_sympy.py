"""Check 1 (sympy).  Symbolic model -> symbolic Jacobian -> characteristic polynomial -> Hurwitz determinants.
Also: number of endemic equilibria, the identities used in SATZ.md, and the Hopf point."""
import sys
import sympy as sp
from examples import EXAMPLES

x, y, P = sp.symbols("x y Phi", positive=True)


def model(p):
    n = len(p["A"])
    p = {k: [sp.nsimplify(str(z)) if not isinstance(z, sp.Basic) else z for z in v] for k, v in p.items()}
    S, I, R = (sp.symbols(f"{c}1:{n + 1}", positive=True) for c in "SIR")
    N = [S[i] + I[i] + R[i] for i in range(n)]
    tot = sum(p["b"][k] * N[k] for k in range(n))
    inc = [p["b"][i] * p["tau"][i] * S[i] * sum(p["b"][j] * N[j] / tot * I[j] / N[j] for j in range(n)) for i in range(n)]
    f = [p["A"][i] - inc[i] - p["d"][i] * S[i] + p["xi"][i] * R[i] for i in range(n)]
    f += [inc[i] - (p["g"][i] + p["d"][i] + p["al"][i]) * I[i] for i in range(n)]
    f += [p["g"][i] * I[i] - (p["d"][i] + p["xi"][i]) * R[i] for i in range(n)]
    return p, list(S) + list(I) + list(R), f


def coefficients(p):
    r = [g + d + a for g, d, a in zip(p["g"], p["d"], p["al"])]
    th = [b * t / s for b, t, s in zip(p["b"], p["tau"], r)]
    a = [u / v for u, v in zip(p["al"], p["d"])]
    c = [1 + a[i] + p["g"][i] / (p["d"][i] + p["xi"][i]) for i in range(len(r))]
    m = [p["b"][i] * p["A"][i] / p["d"][i] for i in range(len(r))]
    return r, th, a, c, m


def equilibrium(p, phi):
    r, th, a, c, m = coefficients(p)
    S, I, R = [], [], []
    for i in range(len(r)):
        lam = p["b"][i] * p["tau"][i] * phi
        I.append(p["A"][i] / p["d"][i] / (r[i] / lam + c[i]))
        S.append(r[i] * I[i] / lam)
        R.append(p["g"][i] * I[i] / (p["d"][i] + p["xi"][i]))
    return S + I + R


def hurwitz(poly):
    a = poly.all_coeffs()
    n = len(a) - 1
    H = sp.Matrix(n, n, lambda i, j: a[2 * (j + 1) - (i + 1)] if 0 <= 2 * (j + 1) - (i + 1) <= n else 0)
    return [H[:k, :k].det(method="berkowitz") for k in range(1, n + 1)]


def run(name):
    p, var, f = model(EXAMPLES[name])
    phis = p.pop("phi")
    r, th, a, c, m = coefficients(p)
    n = len(r)
    H = sum(m[j] * (th[j] * (1 + a[j] * P) / (1 + c[j] * th[j] * P) - 1) for j in range(n))
    roots = sorted(z for z in sp.roots(sp.Poly(sp.numer(sp.together(H)), P)) if z.is_real and z > 0)
    deg = sp.degree(sp.numer(sp.together(H)), P)
    print(f"[{name}] R0 = {sum(u * v for u, v in zip(m, th)) / sum(m)}, group numbers {th}")
    print(f"  endemic equilibria: Phi = {roots} (all positive roots of a polynomial of degree {deg})")
    assert roots == sorted(phis)
    for phi in roots:
        e = dict(zip(var, equilibrium(p, phi)))
        assert all(sp.simplify(z.subs(e)) == 0 for z in f) and all(v > 0 for v in e.values())
        poly = sp.Matrix(f).jacobian(var).subs(e).charpoly(x)
        D = [sp.Integer(1)] + hurwitz(poly)
        assert all(z != 0 for z in D)
        q = [D[k] / D[k - 1] for k in range(1, len(D))]
        ch = sum(1 for u, v in zip([sp.Integer(1)] + q, q) if u * v < 0)
        print(f"  Phi = {phi}: (S, I, R) = {list(e.values())}")
        print(f"    eigenvalues with positive real part: {ch}, none on the imaginary axis; numerically "
              f"{[sp.N(z, 5) for z in sorted(poly.nroots(), key=lambda z: -sp.re(z))[:3]]} ...")


def hopf():
    """Family through `waves`: contact*transmission of group 1 is y, Phi = 1/40 is kept, A_2 = 10 m2(y)."""
    p = dict(A=[1, None], d=[1, 10], g=[5, 5], xi=[4, 4], al=[20, 500], b=[1, 1], tau=[y, 400])
    p = {k: [sp.sympify(z) if z is not None else z for z in v] for k, v in p.items()}
    phi = sp.Rational(1, 40)
    p["A"][1] = sp.Integer(10)
    r, th, a, c, m = coefficients(p)
    T = [th[j] * (1 + a[j] * phi) / (1 + c[j] * th[j] * phi) - 1 for j in range(2)]
    m2 = sp.factor(-T[0] / T[1])
    p["A"][1] = 10 * m2
    assert m2.subs(y, 130) == 8
    p, var, f = model(p)
    e = dict(zip(var, equilibrium(p, phi)))
    J = sp.Matrix(f).jacobian(var).subs(e).applyfunc(sp.cancel)
    poly = J.charpoly(x)
    poly = sp.Poly([sp.cancel(z) for z in poly.all_coeffs()], x)
    lo, hi = sp.Rational(1023, 5), sp.Rational(1024, 5)
    D = [sp.cancel(z) for z in hurwitz(poly)]
    count = lambda z: sp.Poly(z, y).count_roots(lo, hi)
    print(f"[hopf] A_2 = 10*({m2}), interval y in [{lo}, {hi}]")
    for k, z in enumerate(D, 1):
        num, den = sp.fraction(z)
        assert count(den) == 0
        print(f"  Hurwitz determinant {k}: roots in interval {count(num)}, signs at the ends "
              f"{sp.sign(z.subs(y, lo))}, {sp.sign(z.subs(y, hi))}")
    num = sp.numer(D[4])
    common = sp.gcd(num, sp.diff(num, y))
    assert count(num) == 1 and (not common.has(y) or count(common) == 0)
    print("  the root of determinant 5 is simple; y =", [z for z in sp.Poly(num, y).nroots() if sp.im(z) == 0 and lo < z < hi])
    print("  m2 has the signs", sp.sign(m2.subs(y, lo)), sp.sign(m2.subs(y, hi)), "and no root or pole in the interval:",
          count(sp.numer(m2)) == 0 and count(sp.denom(m2)) == 0)


if __name__ == "__main__":
    hopf() if sys.argv[1] == "hopf" else run(sys.argv[1])
