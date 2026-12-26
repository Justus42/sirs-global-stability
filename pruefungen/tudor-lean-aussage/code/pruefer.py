"""Independent check of the statements in lean/SIRS/AgeGroups/Statement.lean (commit 5afee79).

Written from Tudor 1985, equations (2.3), (2.4) and the matrix A on page 139, without using the author's check.py.
All parameters are read from the Lean file. Exact with fractions: assumptions, equilibria, number of solutions, Routh.
The solutions other than the given equilibria are located with about 180 digits. Values after "~" are rounded.
Usage: python3 pruefer.py path/to/Statement.lean        (needs python-flint, numpy, scipy)
"""
import itertools
import re
import sys
from fractions import Fraction as Q

import flint
import numpy as np

fq = lambda q: flint.fmpq(q.numerator, q.denominator)
unq = lambda q: Q(int(q.p), int(q.q))


# ---------- the parameters, read from Lean ----------
def number(s):
    a = [Q(x.strip()) for x in s.split("/")]
    return a[0] / a[1] if len(a) == 2 else a[0]


def read(text, name, n):
    body = text[text.index(f"noncomputable def {name} : Params {n} where"):]
    body = re.sub(r"\s+", " ", body.split("\n\n")[0])
    P = {}
    for key in ["N", "η", "ρ", "μ", "θ", "γ", "ε", "φ"]:
        m = re.search(rf" {key}( _)? := (!\[[^\]]*\]|[0-9/ ]+)", body)
        v = m.group(2)
        if v.startswith("!["):
            P[key] = [number(x) for x in v[2:-1].split(",")]
        else:
            P[key] = number(v) if key == "φ" else [number(v)] * n
    rows = re.findall(r"!\[([^\[\]]*)\]", body[body.index("lam :="):])
    P["lam"] = [[number(x) for x in r.split(",")] for r in rows]
    assert len(P["lam"]) == n and all(len(r) == n for r in P["lam"])
    P["n"] = n
    return P


# ---------- Tudor (2.4) ----------
def rhs(P, S, I):
    n, N, lam = P["n"], P["N"], P["lam"]
    dS, dI = [], []
    for i in range(n):
        new = sum(lam[i][j] * N[j] / N[i] * I[j] for j in range(n)) * S[i]
        rm, th, g, e = P["ρ"][i] + P["μ"][i], P["θ"][i], P["γ"][i], P["ε"][i]
        if i == 0:
            inS, inI = (1 - P["φ"]) / N[0] * sum(a * b for a, b in zip(P["η"], N)), 0
        else:
            c = P["ρ"][i - 1] * N[i - 1] / N[i]
            inS, inI = c * S[i - 1], c * I[i - 1]
        dS.append(-new + inS - (rm + th + e) * S[i] - e * I[i] + e)
        dI.append(new + inI - (rm + g) * I[i])
    return dS + dI


def disease_free(P):
    S = []
    for i in range(P["n"]):
        inflow = (1 - P["φ"]) / P["N"][0] * sum(a * b for a, b in zip(P["η"], P["N"])) if i == 0 \
            else P["ρ"][i - 1] * P["N"][i - 1] / P["N"][i] * S[-1]
        S.append((inflow + P["ε"][i]) / (P["ρ"][i] + P["μ"][i] + P["θ"][i] + P["ε"][i]))
    return S


def charpoly(M):
    k = len(M)
    return flint.fmpq_mat(k, k, [fq(x) for r in M for x in r]).charpoly()


def assumptions(P):
    n, N, r, m = P["n"], P["N"], P["ρ"], P["μ"]
    births = sum(a * b for a, b in zip(P["η"], N))
    ok = {
        "(2.3a),(2.3b)": births / N[0] == r[0] + m[0]
        and all(r[i - 1] * N[i - 1] / N[i] == r[i] + m[i] for i in range(1, n)),
        "rho_n = 0, other rho > 0": r[-1] == 0 and all(x > 0 for x in r[:-1]),
        "eps = 0": all(e == 0 for e in P["ε"]),
        "gamma > theta": all(g > t for g, t in zip(P["γ"], P["θ"])),
        "N, eta, mu, theta, gamma, lam > 0, 0 < phi < 1": min(
            N + P["η"] + m + P["θ"] + P["γ"] + sum(P["lam"], [])) > 0 and 0 < P["φ"] < 1,
    }
    S = disease_free(P)
    assert not any(rhs(P, S, [Q(0)] * n))
    A = [[P["lam"][i][j] * N[j] / N[i] * S[i] - (r[i] + m[i] + P["γ"][i]) * (i == j)
          + (r[j] * N[j] / N[i] if j == i - 1 else 0) for j in range(n)] for i in range(n)]
    p = charpoly(A)
    # A has nonnegative off-diagonal entries: S(A) is its largest real eigenvalue. Bracket it by Sturm.
    lo, hi = Q(0), Q(10**5)
    ok["S(A) > 0 (positive real eigenvalue, Sturm)"] = count_real(p, Q(0), hi) > 0
    while hi - lo > Q(1, 1000):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if count_real(p, mid, hi) else (lo, mid)
    for k, v in ok.items():
        print(f"  {k}: {v}")
        assert v
    print(f"  S(A) in ({float(lo):.3f}, {float(hi):.3f}]")
    L = sum(P["lam"], [])
    print(f"  largest/smallest contact: {float(max(L) / min(L)):.1f}; column sums a_j ~",
          [round(float(sum(P['lam'][i][j] for i in range(n))), 1) for j in range(n)])
    minors = any(P["lam"][i][j] * P["lam"][k][l] != P["lam"][i][l] * P["lam"][k][j]
                 for i, k, j, l in itertools.product(range(n), repeat=4))
    print("  proportionate mixing lam_ij = b_i a_j:", not minors)
    print("  as many contacts from i to j as from j to i (lam_ij N_j = lam_ji N_i):",
          all(P["lam"][i][j] * N[j] == P["lam"][j][i] * N[i] for i in range(n) for j in range(n)))


# ---------- Sturm sequences ----------
def sturm(p):
    p = p // p.gcd(p.derivative())
    seq = [p, p.derivative()]
    while seq[-1].degree() > 0:
        seq.append(-(seq[-2] % seq[-1]))
    return seq


def count_real(p, a, b):
    """Number of distinct real roots in (a, b]."""
    seq = sturm(p)

    def changes(x):
        s = [v > 0 for v in (q(fq(x)) for q in seq) if v != 0]
        return sum(u != v for u, v in zip(s, s[1:]))
    return changes(a) - changes(b)


def real_roots(p, prec=600):
    """The real roots of a squarefree polynomial (rigorous ball arithmetic: a ball is real or avoids the axis)."""
    flint.ctx.prec = prec
    out = []
    for z, mult in p.numer().complex_roots():
        assert mult == 1
        if z.imag == 0:
            m, e = z.real.mid().man_exp()
            out.append(Q(int(m)) * Q(2) ** int(e))
        else:
            assert not z.imag.contains(0)
    return sorted(out)


# ---------- all equilibria, exactly ----------
# With E_i = new infections in group i, S and I are affine functions of E, and (2.4) says
# E_i = S_i * sum_j lam_ij N_j/N_i I_j: n quadrics in n unknowns, so 2^n solutions, one of them E = 0.
# The unknowns below are e = E / (1 + c.E), so that solutions at infinity (1 = c.e) are found as well.
def affine(P):
    n, S, I = P["n"], [], []
    for i in range(n):
        rm = P["ρ"][i] + P["μ"][i]
        s, inf = [Q(0)] * (n + 1), [Q(0)] * (n + 1)      # last entry: constant
        if i == 0:
            s[n] = (1 - P["φ"]) * rm
        else:
            s, inf = [rm * x for x in S[-1]], [rm * x for x in I[-1]]
        s[i] -= 1
        inf[i] += 1
        S.append([x / (rm + P["θ"][i]) for x in s])
        I.append([x / (rm + P["γ"][i]) for x in inf])
    return S, I


def all_equilibria(P):
    n = P["n"]
    S, I = affine(P)
    c = [Q(1), Q(2, 3), Q(7, 5), Q(11, 13)][:n]
    change = lambda v: [x - v[n] * y for x, y in zip(v, c)] + [v[n]]
    S0, I0 = S, I
    S, I = [change(v) for v in S], [change(v) for v in I]
    unit = lambda j: tuple(int(k == j) for k in range(n))
    add = lambda a, b: tuple(x + y for x, y in zip(a, b))
    zero = (0,) * n
    mon = [unit(j) for j in range(n)] + [zero]
    quadrics = []
    for i in range(n):
        f = [sum(P["lam"][i][j] * P["N"][j] / P["N"][i] * I[j][k] for j in range(n)) for k in range(n + 1)]
        q = {unit(i): Q(-1)}                        # - e_i (1 - c.e)
        for j in range(n):
            m = add(unit(i), unit(j))
            q[m] = q.get(m, 0) + c[j]
        for a, b in itertools.product(range(n + 1), repeat=2):
            m = add(mon[a], mon[b])
            q[m] = q.get(m, 0) + S[i][a] * f[b]
        quadrics.append(q)
    deg = n + 1
    monos = [m for m in itertools.product(range(deg + 1), repeat=n) if sum(m) <= deg]
    basis = [m for m in itertools.product(range(2), repeat=n)]
    others = [m for m in monos if m not in basis]
    col = {m: k for k, m in enumerate(others + basis)}
    rows = []
    for q in quadrics:
        for sh in monos:
            if sum(sh) <= deg - 2:
                r = [Q(0)] * len(col)
                for m, v in q.items():
                    r[col[add(m, sh)]] += v
                rows.append(r)
    M, rank = flint.fmpq_mat(len(rows), len(col), [fq(x) for r in rows for x in r]).rref()
    assert rank == len(others) and all(M[k, k] == 1 for k in range(rank))
    print(f"  polynomial system: exactly 2^{n} = {2**n} complex solutions with multiplicity (projective)")
    size = len(basis)

    def normal(m):
        if m in basis:
            return [Q(int(m == b)) for b in basis]
        k = col[m]
        return [-unq(M[k, len(others) + b]) for b in range(size)]
    # A linear form separates the solutions; multiplication by it has the values at the solutions as eigenvalues.
    weights = [3, 5, 7, 11][:n]
    mult = [[sum(w * v for w, v in zip(weights, vs)) for vs in zip(*[normal(add(b, unit(j))) for j in range(n)])]
            for b in basis]
    p = charpoly(mult)
    assert p.gcd(p.derivative()).degree() == 0
    roots = real_roots(p)
    print(f"  the {size} solutions are simple; {len(roots)} are real, {size - len(roots)} are not")
    found = []
    for t in roots:
        # The vector of the values of the basis monomials is an eigenvector of mult. All quadrics vanish at 0,
        # so the monomial 1 decouples; the vector is normalized by (linear form) = t.
        free = [k for k in range(size) if basis[k] != zero]
        lin = [Q(sum(w for j, w in enumerate(weights) if basis[k] == unit(j))) for k in free]
        lines = [lin] + [[mult[r][k] - (t if r == k else 0) for k in free] for r in free[1:]]
        eqs = flint.fmpq_mat(size - 1, size - 1, [fq(v) for line in lines for v in line])
        x = eqs.solve(flint.fmpq_mat(size - 1, 1, [fq(t)] + [fq(Q(0))] * (size - 2)))
        val = {basis[m]: unq(x[k, 0]) for k, m in enumerate(free)}
        scale = 1 - sum(c[j] * val[unit(j)] for j in range(n))
        if abs(scale) < Q(1, 10**15):
            print("    at infinity")
            continue
        E = [val[unit(j)] / scale for j in range(n)]
        Sv = [sum(S0[i][j] * E[j] for j in range(n)) + S0[i][n] for i in range(n)]
        Iv = [sum(I0[i][j] * E[j] for j in range(n)) + I0[i][n] for i in range(n)]
        found.append((Sv, Iv))
    inner = []
    for Sv, Iv in found:
        m = min(Sv + Iv + [1 - a - b for a, b in zip(Sv, Iv)])
        kind = "INTERIOR" if m > Q(1, 10**12) else ("on the boundary (E = 0)" if max(map(abs, Iv)) < Q(1, 10**15) else "outside B")
        print("   ", kind, " S ~", [f"{float(x):.5g}" for x in Sv], " I ~", [f"{float(x):.4g}" for x in Iv])
        if kind == "INTERIOR":
            inner.append((Sv, Iv))
    return inner


def jacobian(P, S, I):
    """Exact: the equations are quadratic, so central differences are exact."""
    n, x = P["n"], S + I
    cols = []
    for k in range(2 * n):
        u, v = x[:], x[:]
        u[k] += 1
        v[k] -= 1
        a, b = rhs(P, u[:n], u[n:]), rhs(P, v[:n], v[n:])
        cols.append([(c - d) / 2 for c, d in zip(a, b)])
    return [list(r) for r in zip(*cols)]


def routh(p):
    """Number of roots with positive real part (regular Routh table, exact)."""
    c = [unq(p[k]) for k in range(p.degree(), -1, -1)]
    r0, r1 = c[0::2], c[1::2]
    r1 += [Q(0)] * (len(r0) - len(r1))
    first = [r0[0], r1[0]]
    for _ in range(len(c) - 2):
        assert r1[0] != 0
        r0, r1 = r1, [(r1[0] * r0[k + 1] - r0[0] * r1[k + 1]) / r1[0] for k in range(len(r0) - 1)] + [Q(0)]
        first.append(r1[0])
    assert all(first)
    return sum((a > 0) != (b > 0) for a, b in zip(first, first[1:]))


def exact_state(P, Sv, Iv, given):
    """The given fractions are an exact equilibrium in the interior and agree with the computed root."""
    S, I = given
    assert not any(rhs(P, S, I)) and min(S + I + [1 - a - b for a, b in zip(S, I)]) > 0
    assert max(abs(a - b) for a, b in zip(S + I, Sv + Iv)) < Q(1, 10**12)
    J = jacobian(P, S, I)
    k = routh(charpoly(J))
    ev = sorted(np.linalg.eigvals(np.array(J, float)), key=lambda z: -z.real)[:3]
    print("  equilibrium", [str(x) for x in S], [str(x) for x in I], "exact;",
          f"{k} eigenvalues with positive real part (Routh, exact); ~", np.round(ev, 4))


fr = lambda s: [Q(x) for x in s.replace(";", " ").split()]
GIVEN4 = [   # from AUSSAGE.md
    (fr("24187/30000; 130321/300000; 130321/1200000; 7428297/80000000"), fr("19/93750; 261877/375000000; 120294377/187500000000; 359426667/15625000000000")),
    (fr("361/625; 253783/600000; 912247/4800000; 27237089/240000000"), fr("171/250000; 24947/93750000; 167387701/375000000000; 13319420413/93750000000000")),
    (fr("361/800; 116603/300000; 130321/500000; 56950277/480000000"), fr("19/20000; 323/3750000; 286007/1250000000; 2039697709/7500000000000"))]
GIVEN3 = [(fr("19/25; 38/75; 152/375"), fr("3/10000; 6809/15000000; 1206809/7500000000"))]


# ---------- statement (a): random search with a positive control ----------
def search_a(n, starts=4000, steps=3000, seed=1):
    """Is there a matrix lam >= 0 with two equilibria, given the forces F, F'? It exists iff every ratio F'_i/F_i
    lies between min and max of I'_j/I_j. Maximizes the margin of this condition by random local search, where the
    largest |log(F'_i/F_i)| is kept at 1, so that F = F' is excluded."""
    rnd = np.random.default_rng(seed)

    def margin(x):
        v = x[:, 4 * n:]
        lf = (v / np.abs(v).max(1, keepdims=True)).T
        a, th, g, F = [np.exp(u) for u in np.split(x[:, :4 * n], 4, axis=1)]
        logs = []
        for force in (F, F * np.exp(lf.T)):
            s, i, out = 1.0, 0.0, []
            for k in range(n):
                s = a[:, k] * s / (force[:, k] + a[:, k] + th[:, k])
                i = (force[:, k] * s + a[:, k] * i) / (a[:, k] + g[:, k])
                out.append(np.log(i))
            logs.append(np.array(out))
        r = logs[1] - logs[0]
        return np.minimum(r.max(0) - lf.max(0), lf.min(0) - r.min(0))
    x = rnd.normal(0, 1.5, (starts, 5 * n))
    best = margin(x)
    for _ in range(steps):
        y = np.clip(x + rnd.normal(0, 1, x.shape) * 10 ** rnd.uniform(-3, 0, (starts, 1)), -12, 12)
        m = margin(y)
        better = m > best
        x[better], best[better] = y[better], m[better]
    return (best > 1e-6).sum(), best.max()


# ---------- zero contacts make the second half of the conjecture fail trivially ----------
def trivial():
    n = 3
    P = {"n": n, "N": [Q(1)] * 3, "η": [Q(1, 3)] * 3, "ρ": [Q(1), Q(1), Q(0)], "μ": [Q(0), Q(0), Q(1)],
         "θ": [Q(0)] * 3, "γ": [Q(1)] * 3, "ε": [Q(0)] * 3, "φ": Q(0),
         "lam": [[Q(4), Q(0), Q(0)], [Q(0)] * 3, [Q(0)] * 3]}
    S, I = [Q(1, 2)] * 3, [Q(1, 4), Q(1, 8), Q(1, 16)]
    assert not any(rhs(P, S, I))
    A11 = P["lam"][0][0] * disease_free(P)[0] - 2
    print("  lam_11 = 4, all other contacts 0: interior equilibrium S = 1/2, I = (1/4, 1/8, 1/16);",
          "eigenvalue of A:", A11)
    d = rhs(P, [Q(1, 2)] * 3, [Q(0), Q(1, 4), Q(1, 4)])
    print("  start with I_1 = 0, I_2 > 0: I_1' =", d[3], "so I_1 = 0 for ever and the solution misses the equilibrium")


# ---------- three groups: solutions that start close to the equilibrium ----------
def simulate(P, given):
    from scipy.integrate import solve_ivp
    n = P["n"]
    e = np.array(given[0] + given[1], float)
    lam = np.array([[float(P["lam"][i][j] * P["N"][j] / P["N"][i]) for j in range(n)] for i in range(n)])
    rm = np.array([float(a + b) for a, b in zip(P["ρ"], P["μ"])])
    th, g = np.array(P["θ"], float), np.array(P["γ"], float)

    def f(_, x):
        S, I = x[:n], np.exp(x[n:])                  # logarithms of I: I becomes very small between epidemics
        new = lam @ I * S
        return np.concatenate([-new + rm * np.concatenate([[1 - float(P["φ"])], S[:-1]]) - (rm + th) * S,
                               (new + rm * np.concatenate([[0], I[:-1]])) / I - (rm + g)])
    for k in (1e-3, 1e-5):
        x0 = e.copy()
        x0[n:] = np.log(x0[n:] * (1 + k))
        sol = solve_ivp(f, (0, 200), x0, method="LSODA", rtol=1e-9, atol=1e-11, dense_output=True)
        assert sol.success
        x = sol.sol(np.linspace(0, 200, 200001))
        x[n:] = np.exp(x[n:])
        d = np.abs(x - e[:, None]).max(0)
        print(f"  start: infective * (1 + {k:g}), distance {d[0]:.1e}; largest distance in t = 0-1, 20-40, 100-150, 150-200:",
              *[f"{d[a * 1000:b * 1000 + 1].max():.2e}" for a, b in ((0, 1), (20, 40), (100, 150), (150, 200))])


if __name__ == "__main__":
    text = open(sys.argv[1], encoding="utf-8").read()
    for name, n, given in (("threeGroups", 3, GIVEN3), ("fourGroups", 4, GIVEN4)):
        print("==", name)
        P = read(text, name, n)
        assumptions(P)
        inner = all_equilibria(P)
        print(f"  interior equilibria: {len(inner)}")
        assert len(inner) == len(given)
        for s, g in zip(sorted(inner, reverse=True), sorted(given, reverse=True)):
            exact_state(P, *s, g)
    print("== statement (a), random search ~")
    for n in (2, 3, 4):
        hits, best = search_a(n)
        print(f"  n = {n}: {hits} of 4000 searches find two equilibria, best margin {best:.3g}"
              + ("  (positive control)" if n == 4 else ""))
    print("== zero contacts")
    trivial()
    print("== three groups, solutions ~")
    simulate(read(text, "threeGroups", 3), GIVEN3[0])
