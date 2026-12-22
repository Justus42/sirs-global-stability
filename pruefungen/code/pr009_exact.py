"""Audit of pull request 9: exact check of the two-city statement; written from the plain-text
statement, uses no code of the pull request. Needs sympy. Runs in about 15 seconds.
"""
from fractions import Fraction as F
import random, sympy as sp

# --- A: symbolic identity for V' (free parameters: x*, y*, gamma, v-ratios, diagonal rates) ---
def data(W, g, d, X, Y, Z):
    Q = [X[i]*Z[i]*W[i][1-i]*Y[1-i]/((g[i]+d[i])*(1-Z[i])*Y[i]) for i in (0, 1)]
    c = [W[1-i][i]*Y[i]*(1-Z[1-i]) for i in (0, 1)]
    a = [c[i]/X[i] for i in (0, 1)]
    b = [c[i]*d[i]/(X[i]*g[i]) for i in (0, 1)]
    return Q, a, b, c
def vdot(W, g, d, X, Y, Z, w, x, y, z):
    a, b, c = w; s = 0
    for i in (0, 1):
        dy = x[i]*(W[i][0]*y[0]+W[i][1]*y[1])-g[i]*y[i]; dz = g[i]*y[i]-d[i]*z[i]
        s += a[i]*(x[i]-X[i])*(-dy-dz)+b[i]*(z[i]-Z[i])*dz+c[i]*(1-Y[i]/y[i])*dy
    return s
S = lambda n: sp.symbols(n, positive=True)
Ys, Zs = S('Y0:2'), S('Z0:2'); Xs = [1-Ys[i]-Zs[i] for i in (0, 1)]
g = S('g0:2'); W01, W10 = S('W01 W10'); y, z = S('y0:2'), S('z0:2')
x = [1-y[i]-z[i] for i in (0, 1)]
d = [g[i]*Ys[i]/Zs[i] for i in (0, 1)]                       # z-equation
W = [[(g[0]*Ys[0]/Xs[0]-W01*Ys[1])/Ys[0], W01], [W10, (g[1]*Ys[1]/Xs[1]-W10*Ys[0])/Ys[1]]]  # y-equation
Q, a, b, c = data(W, g, d, Xs, Ys, Zs)
G = [(1-z[i])/(1-Zs[i]) for i in (0, 1)]; t = (y[1]/Ys[1])/(y[0]/Ys[0])
K = W01*W10*Ys[0]*Ys[1]*(1-Zs[0])*(1-Zs[1])
rhs = K*(G[0]*(1-t)+G[1]*(1-1/t)-(1-G[0])**2/Q[0]-(1-G[1])**2/Q[1]) - sum(
    c[i]/Xs[i]*(x[i]-Xs[i])**2*(W[i][0]*y[0]+W[i][1]*y[1]) for i in (0, 1))
print("A: V' minus closed form =", sp.cancel(sp.together(vdot(W, g, d, Xs, Ys, Zs, (a, b, c), x, y, z)-rhs)))

# --- B: the example ---
W = [[F(1), F(2)], [F(1), F(4)]]; g = [F(1), F(3)]; d = [F(1), F(1)]
X = [F(1, 2)]*2; Y = [F(1, 4), F(1, 8)]; Z = [F(1, 4), F(3, 8)]
Q, *w = data(W, g, d, X, Y, Z)
print("B: residuals", [X[i]*(W[i][0]*Y[0]+W[i][1]*Y[1])-g[i]*Y[i] for i in (0, 1)], [g[i]*Y[i]-d[i]*Z[i] for i in (0, 1)],
      "sum", [X[i]+Y[i]+Z[i] for i in (0, 1)], "Q", list(map(str, Q)), "det", W[0][0]*W[1][1]-W[0][1]*W[1][0],
      "eig", sp.Matrix([[1, 2], [sp.Rational(1, 3), sp.Rational(4, 3)]]).eigenvals(), "V'(eq)", vdot(W, g, d, X, Y, Z, w, X, Y, Z))

# --- C: exact random search, all arithmetic rational ---
R = random.Random(9)
def frac(lo, hi, n=10**4): return F(R.randint(1, n)*(hi-lo), n)+lo
def split():                                            # (x, y, z) sum 1, y > 0, wide range
    p = [F(R.randint(1, 1000), 10**R.randint(0, 5)) for _ in range(3)]; s = sum(p); return [q/s for q in p]
def system(eps=None):
    e = [split(), split()]; X, Y, Z = map(list, zip(*e))
    g = [F(R.randint(1, 100), 10**R.randint(0, 2)) for _ in (0, 1)]; d = [g[i]*Y[i]/Z[i] for i in (0, 1)]
    W = [[0, 0], [0, 0]]
    for i in (0, 1):
        tot = g[i]*Y[i]/X[i]; th = R.choice([F(1), frac(0, 1)]); W[i][1-i] = th*tot/Y[1-i]; W[i][i] = (1-th)*tot/Y[i]
    return W, g, d, X, Y, Z
def states(X, Y, Z, n):
    for k in range(n):
        m = k % 4
        s = [split(), split()]
        if m == 1:                                       # both near y = 0, ratio chosen as in the worst case
            z = [frac(0, 1) for _ in (0, 1)]; h = F(1, 10**R.randint(2, 9))
            r = F(round((float((1-z[1])/(1-Z[1]))/max(float((1-z[0])/(1-Z[0])), 1e-9))**.5*10**6)+1, 10**6)
            s = [[1-z[0]-Y[0]*h, Y[0]*h, z[0]], [1-z[1]-Y[1]*h*r, Y[1]*h*r, z[1]]]
        if m == 2:                                       # near the equilibrium
            h = F(1, 10**R.randint(1, 5))
            s = [[(1-h)*q+h*p for q, p in zip((X[i], Y[i], Z[i]), s[i])] for i in (0, 1)]
        if m == 3:                                       # one city near y = 0
            i = R.randint(0, 1); h = F(1, 10**R.randint(3, 9)); zz = frac(0, 1); s[i] = [1-zz-h, h, zz]
        if all(min(q) >= 0 and q[1] > 0 for q in s): yield list(zip(*s))
def run(cond, nsys, nst):
    ns = ne = bad = badsys = 0; edge = 0
    while ns < nsys:
        P = system(); Q, *w = data(*P); m = max(Q[0]+Q[1]/4, Q[1]+Q[0]/4)
        if not cond(Q, P): continue
        ns += 1; hit = 0; edge += F(9, 10) < m <= 1
        assert vdot(*P, w, *P[3:]) == 0 and min(map(min, w)) > 0
        for x, y, z in states(*P[3:], nst):
            ne += 1; hit += vdot(*P, w, x, y, z) >= 0
        bad += hit; badsys += hit > 0
    print(f"   systems {ns} (margin < 10 %: {edge}), states {ne}, V' >= 0 at {bad} states in {badsys} systems")
B = lambda Q: max(Q[0]+Q[1]/4, Q[1]+Q[0]/4) <= 1
print("C0: control, condition clearly violated (max > 4)"); run(lambda Q, P: max(Q) > 4, 60, 200)
print("C1: condition holds"); run(lambda Q, P: B(Q), 250, 200)
print("C2: condition holds, margin < 10 %"); run(lambda Q, P: B(Q) and max(Q[0]+Q[1]/4, Q[1]+Q[0]/4) > F(9, 10), 100, 200)
n = v = 0
while n < 3000:
    P = system()
    W, g, d, X, Y, Z = P
    q = data(*P)[0]; assert all(q[i] <= g[i]**2/(d[i]*(g[i]+d[i])) for i in (0, 1))
    if all(d[i] >= F(3, 4)*g[i] for i in (0, 1)): n += 1; v += not B(q)
print("C3: delta >= 3/4 gamma:", n, "systems, condition violated in", v, "; Q bound never violated")

# --- D: is 3/4 the exact border of the rate rule? Q -> gamma^2/(delta(gamma+delta)) as W_ii = 0, x* -> 0 ---
def sup(r): return 1/(r*(1+r))
print("D: sup Q at delta/gamma = 3/4:", sup(F(3, 4)), "; needed <= 4/5:", sup(F(3, 4)) <= F(4, 5), "; smallest ratio:", sp.solve(sp.Symbol('r')*(1+sp.Symbol('r'))-sp.Rational(5, 4)))
