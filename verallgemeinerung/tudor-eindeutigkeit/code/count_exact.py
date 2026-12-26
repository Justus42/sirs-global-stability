"""Second, independent route for Example 1: exact count of all equilibria, integers and fractions only.

Uses nothing from certificate.py or examples.py; the numbers are typed in again.  With p = I_2 and q = I_4 the
steady states of Example 1 satisfy two polynomial equations.  The first is linear in q, so q = p * U(p) / V(p).
Inserting q in the second leaves one polynomial in p.  Sturm's theorem counts its roots.
Every root with 0 < p < 1 and q > 0 is an equilibrium with all S_i > 0 and I_i > 0, and there are no others.
"""
from fractions import Fraction as Q

N = [Q(15), Q(10), Q(35), Q(15)]
G = Q(26)
d = [1 / N[0], 1 / N[1], 1 / N[2], 1 / N[3]]        # rho_i + mu_i, births per year = 1
g = [v + G for v in d]
c14, c22 = Q(104) * N[3] / N[0], Q(52)              # lambda_ij N_j / N_i
c32, c44 = Q(130) * N[1] / N[2], Q(156)


def trim(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def add(a, b, s=1):
    k = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(k)])


def mul(*fs):
    out = [Q(1)]
    for f in fs:
        r = [Q(0)] * (len(out) + len(f) - 1) if f and out else []
        for i, a in enumerate(out):
            for j, b in enumerate(f):
                r[i + j] += a * b
        out = trim(r)
    return out


def rem(a, b):
    a = a[:]
    while len(a) >= len(b):
        f, k = a[-1] / b[-1], len(a) - len(b)
        a = trim([v - (f * b[i - k] if i >= k else 0) for i, v in enumerate(a[:-1])])
    return a


def val(f, x):
    r = Q(0)
    for a in reversed(f):
        r = r * x + a
    return r


def chain(f):
    out = [f, [i * a for i, a in enumerate(f)][1:]]
    while True:
        r = rem(out[-2], out[-1])
        if not r:
            return out
        out.append([-v for v in r])


def variations(ch, x):
    s = [v for v in (val(f, x) for f in ch) if v]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def roots(f, lo, hi, width):
    """Disjoint intervals (a, b], one simple root in each, all roots of f in (lo, hi]."""
    ch = chain(f)
    assert len(ch[-1]) == 1                          # square-free
    todo, out = [(lo, hi)], []
    while todo:
        a, b = todo.pop()
        k = variations(ch, a) - variations(ch, b)
        if k == 1 and b - a < width:
            out.append((a, b))
        elif k:
            m = (a + b) / 2
            todo += [(a, m), (m, b)]
    return sorted(out)


def no_root(f, a, b):
    ch = chain(f)
    return val(f, a) != 0 and variations(ch, a) == variations(ch, b)


p, one = [Q(0), Q(1)], [Q(1)]
D2, D3 = [d[1], c22], [d[2], c32]
# first equation, q = p U / V
U = mul([d[0] * g[0]], add([c22 * d[1]], mul([g[1]], D2), -1))
V = mul([c14], D2, [-d[0] * d[1], g[0] * g[1]])
P = mul(p, U)
D1 = add(mul([d[0]], V), mul([c14], P))             # (d1 + c14 q) V
D4 = add(mul([d[3]], V), mul([c44], P))             # (d4 + c44 q) V
k = d[0] * d[1] * d[2]
left = mul(P, [g[3] * g[2]], D4, D1, D2, D3)                                  # times V^3
right = add(mul([c44 * d[3] * g[2] * k], P, V, V),
            mul([d[3]], p, D4, add(mul([c32 * k], V), mul([d[2]], D1, D2, D3))))
F = add(left, right, -1)
while F[0] == 0:                                    # p = 0 is the state without infection
    F = F[1:]

if __name__ == "__main__":
    print("degree of the final polynomial:", len(F) - 1)
    found = []
    # where V = 0 the first equation would need U = 0 as well
    p0 = d[0] * d[1] / (g[0] * g[1])
    assert val(V, p0) == 0 and val(U, p0) != 0 and all(v > 0 for v in D2)
    for a, b in roots(F, Q(0), Q(1), Q(1, 2 ** 70)):
        assert no_root(U, a, b) and no_root(V, a, b)
        q = a * val(U, a) / val(V, a)
        ok = q > 0
        print(f"root p = I_2 = {float(a):.10f}   q = I_4 = {float(q):+.10f}   infection equilibrium: {ok}")
        if ok:
            found.append((float(a), float(q)))
    print("equilibria with infection, exact count:", len(found))
    print("ALL CHECKS PASSED" if len(found) == 3 else "FAILED")
