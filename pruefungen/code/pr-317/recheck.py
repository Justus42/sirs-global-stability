"""Independent recheck of the two examples of pull request 317 against Tudor 1985, equations (2.3), (2.4), page 139.

Written from the pages of the paper, after reading the author's check.py, so not blind; the methods for S(A)
(positive vector), instability (Routh) and the number of equilibria are different. The population is typed in from the table in
AUSSAGE.md, the contacts and equilibria are read from the Lean files. Everything printed without "~" is exact.
Usage: python3 recheck.py PATH/TO/REPO
"""
import re, sys
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
R = Path(sys.argv[1]) / "lean/SIRS/AgeGroups"
st, ex = (R / "Statement.lean").read_text(), (R / "Examples.lean").read_text()
vec = lambda s: [Q(x.replace(" ", "")) for x in s.split(",")]

def example(name, n):
    body = st[st.index("noncomputable def " + name):]
    body = body[body.index("lam := ![") + 9:]
    lam = [vec(r) for r in re.findall(r"\[([^\[\]]*)\]", body[:body.index("]]") + 1])]
    assert len(lam) == n and all(len(r) == n for r in lam)
    N = [Q(1), Q(19, 20), Q(361, 400), Q(6859, 8000)][:n]
    eta = [Q(8000, 29679) if n == 4 else Q(400, 1141)] * n
    return dict(n=n, N=N, eta=eta, rho=[Q(19, 20)] * (n - 1) + [Q(0)], mu=[Q(1, 20)] * (n - 1) + [Q(1)],
                th=[Q(1, 19)] * n, ga=[Q(499)] * n, phi=Q(1, 20), lam=lam)

def rhs(P, S, I):
    n, N, rho, mu = P["n"], P["N"], P["rho"], P["mu"]
    out = []
    for i in range(n):
        J = sum(P["lam"][i][j] * N[j] / N[i] * I[j] for j in range(n))
        a = (1 - P["phi"]) / N[0] * sum(e * m for e, m in zip(P["eta"], N)) if i == 0 else rho[i-1] * N[i-1] / N[i] * S[i-1]
        b = 0 if i == 0 else rho[i-1] * N[i-1] / N[i] * I[i-1]
        out.append((-J * S[i] + a - (rho[i] + mu[i] + P["th"][i]) * S[i], J * S[i] + b - (rho[i] + mu[i] + P["ga"][i]) * I[i]))
    return [x for x, _ in out] + [y for _, y in out]

def jac(P, x):  # the model is quadratic, so central differences are exact
    m, cols = len(x), []
    for k in range(m):
        u, v = list(x), list(x); u[k] += 1; v[k] -= 1
        a, b = rhs(P, u[:m//2], u[m//2:]), rhs(P, v[:m//2], v[m//2:])
        cols.append([(p - q) / 2 for p, q in zip(a, b)])
    return [[cols[k][i] for k in range(m)] for i in range(m)]

def charpoly(A):  # Faddeev-LeVerrier
    n, c = len(A), [Q(1)]; M = [[Q(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = [[sum(A[i][l] * M[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(A[i][l] * M[l][i] for i in range(n) for l in range(n)) / k)
    return c

def unstable_count(c):  # Routh: number of roots with positive real part
    a, b = c[0::2], c[1::2]; b = b + [Q(0)] * (len(a) - len(b)); first = [a[0]]
    while any(b):
        assert b[0] != 0
        first.append(b[0])
        nxt = [(b[0] * a[k+1] - a[0] * b[k+1]) / b[0] for k in range(len(a) - 1)] + [Q(0)]
        a, b = b, nxt
    assert len(first) == len(c)
    return sum(x * y < 0 for x, y in zip(first, first[1:]))

def check(P, name, eqs):
    n, N, rho, mu = P["n"], P["N"], P["rho"], P["mu"]
    print("==", name)
    assert sum(e * m for e, m in zip(P["eta"], N)) / N[0] == rho[0] + mu[0]
    assert all(rho[i-1] * N[i-1] / N[i] == rho[i] + mu[i] for i in range(1, n))
    assert all(x > 0 for r in P["lam"] for x in r) and all(g > t > 0 for g, t in zip(P["ga"], P["th"]))
    print("(2.3a), (2.3b), positive, gamma > theta: ok")
    F = []
    for i in range(n):
        F.append(((1 - P["phi"]) * (rho[0] + mu[0]) if i == 0 else rho[i-1] * N[i-1] / N[i] * F[-1]) / (rho[i] + mu[i] + P["th"][i]))
    assert not any(rhs(P, F, [Q(0)] * n))
    A = [[P["lam"][i][j] * N[j] / N[i] * F[i] - (rho[i] + mu[i] + P["ga"][i]) * (i == j)
          + (rho[j] * N[j] / N[i] if j == i - 1 else 0) for j in range(n)] for i in range(n)]
    w, V = np.linalg.eig(np.array(A, float)); v = [Q(abs(float(t))).limit_denominator(10**9) for t in V[:, w.real.argmax()].real]
    c = min(sum(a * b for a, b in zip(r, v)) / v[i] for i, r in enumerate(A))
    assert c > 0 and min(v) > 0
    print("S(A) >=", int(c), "by a positive vector")
    for S, I in eqs:
        assert not any(rhs(P, S, I)) and all(s > 0 and i > 0 and s + i < 1 for s, i in zip(S, I))
        J = jac(P, S + I)
        print("equilibrium S1 =", S[0], "exact; eigenvalues with positive real part:", unstable_count(charpoly(J)),
              "~", np.round(max(np.linalg.eigvals(np.array(J, float)), key=lambda z: (z.real, z.imag)), 4))
    lam = P["lam"]
    print("largest/smallest contact ~", round(float(max(map(max, lam)) / min(map(min, lam))), 1),
          "| proportionate form b_i a_j:", all(lam[i][j] * lam[0][0] == lam[i][0] * lam[0][j] for i in range(n) for j in range(n)),
          "| reciprocal:", all(lam[i][j] * N[j] == lam[j][i] * N[i] for i in range(n) for j in range(n)))

P4, P3 = example("fourGroups", 4), example("threeGroups", 3)
t = ex[ex.index("theorem fourGroups_theorem"):]
v = [vec(x) for x in re.findall(r"!\[([^\[\]]*)\]", t)]
E4 = [(v[0], v[1]), (v[2], v[3]), (v[4], v[5])]
E3 = [(vec("19/25,38/75,152/375"), vec("3/10000,6809/15000000,1206809/7500000000"))]
check(P4, "four groups", E4); check(P3, "three groups", E3)
# the same numbers in AUSSAGE.md
md = (Path(sys.argv[1]) / "verallgemeinerung/tudor-lean/AUSSAGE.md").read_text()
for lab, (S, I) in zip(("vier, A", "vier, Mitte", "vier, B", "drei"), E4 + E3):
    row = next(l for l in md.splitlines() if l.startswith(f"| {lab} |")).split("|")
    assert [Q(x) for x in row[2].split(";")] == S and [Q(x) for x in row[3].split(";")] == I
print("equilibria in AUSSAGE.md equal those in Lean")
fl = lambda P: {k: (np.array(x, float) if isinstance(x, list) else float(x) if isinstance(x, Q) else x) for k, x in P.items()}
def fast(P):  # variables S and log I, so that no fraction becomes negative
    p = fl(P); W = p["lam"] * p["N"][None, :] / p["N"][:, None]; n = p["n"]; k = p["rho"] + p["mu"]
    def f(t, x):
        S, I = x[:n], np.exp(x[n:]); J = W @ I
        return np.r_[-J * S + k * np.r_[1 - p["phi"], S[:-1]] - (k + p["th"]) * S,
                     (J * S + k * np.r_[0, I[:-1]]) / I - (k + p["ga"])]
    return f
# ~ how many equilibria with four groups? Newton from random infection rates (a hint only)
rng = np.random.default_rng(1); p = fl(P4); W = p["lam"] * p["N"][None, :] / p["N"][:, None]; found = set()
def gap(q):
    J = np.exp(q); s, i, I = .95, 0., []
    for j in J: s = s / (20 / 19 + j); i = (i + j * s) / 500; I.append(i)
    return np.log(W @ np.array(I)) - q
for _ in range(4000):
    q, _, ok, _ = fsolve(gap, rng.uniform(-5, 5, 4), full_output=True)
    if ok == 1 and abs(gap(q)).max() < 1e-9: found.add(tuple(np.round(q, 5)))
print("~ four groups, equilibria found from 4000 random starts:", len(found), "S1 =", sorted(round(float(.95 / (20/19 + np.exp(q[0]))), 5) for q in found))
# ~ three groups: does a solution near the equilibrium leave it?
x0 = np.array([float(a) for a in E3[0][0]] + [np.log(float(a)) for a in E3[0][1]]); f = fast(P3)
assert abs(f(0, x0)).max() < 1e-9
times = ((0, 10), (10, 20), (20, 40), (50, 60))
for d in (1e-4, 1e-2):
    s = solve_ivp(f, (0, 60), np.r_[x0[:2], x0[2] + d, x0[3:]], method="LSODA", rtol=1e-9, atol=1e-10, dense_output=True)
    assert s.success
    g = lambda a, b: np.abs(s.sol(np.linspace(a, b, 4000))[:3] - x0[:3, None]).max()
    print(f"~ three groups, S3 moved by {d}: largest distance of S1, S2, S3 in t", *(f"{a}-{b}: {g(a, b):.4f};" for a, b in times))
