"""Second addendum (pull request 227): the remark after Theorem 3 and the proof of Theorem 3.3 of Liu and Tian 2020.

1. Remark: U' equals exactly the printed bound plus the two printed movement terms (Fractions, logarithms kept as
   symbols), for random networks with N^T P = 0, also one-way rings and very different city sizes.
2. Liu and Tian: L' for their model (1.3) with d1 = d2 = d3, symmetric weights, three nodes, all symbolic (sympy).
"""
import random
from fractions import Fraction as Q
from collections import defaultdict
import sympy as sp

rnd = random.Random(7); q = lambda b=40: Q(rnd.randint(1, b), rnd.randint(1, b))
def circulation(n):                    # flows N_i P_ij with equal row and column sums: random sum of cycles
    F = [[Q(0)]*n for _ in range(n)]
    for _ in range(rnd.randint(1, 5)):
        c = rnd.sample(range(n), rnd.randint(2, n)) if n > 1 else []; w = q()
        for a, b in zip(c, c[1:] + c[:1]): F[a][b] += w
    return F
ok = asym = 0; T = 2000
for _ in range(T):
    n = rnd.randint(1, 6); R = range(n); F = circulation(n); N = [q()*rnd.choice((1, 100)) for _ in R]
    P = [[F[i][j]/N[i] if i != j else Q(0) for j in R] for i in R]
    for i in R: P[i][i] = -sum(P[i])
    assert all(sum(N[i]*P[i][j] for i in R) == 0 for j in R); asym += any(F[i][j] != F[j][i] for i in R for j in R)
    g, d = q(), q()/50; B = g*(1 + q()); xs = g/B; ys = (1 - xs)*d/(g + d); zs = g*ys/d; assert xs + ys + zs == 1
    t = [[rnd.randint(1, 60) for _ in range(3)] for _ in R]; x, y, z = ([Q(a[k], sum(a)) for a in t] for k in range(3))
    dy = [B*x[i]*y[i] - g*y[i] + sum(P[i][j]*y[j] for j in R) for i in R]
    dz = [g*y[i] - d*z[i] + sum(P[i][j]*z[j] for j in R) for i in R]
    left = sum(N[i]*((1 - ys/y[i])*dy[i]/B + (z[i] - zs)*dz[i]/g) for i in R)
    bound = -sum(N[i]*((y[i] - ys)**2 + d/g*(z[i] - zs)**2) for i in R); logs = defaultdict(Q)
    for i in R:
        for j in R:
            if i != j:
                bound -= ys/B*N[i]*P[i][j]*(y[j]/y[i] - 1) + N[i]*P[i][j]*(z[j] - z[i])**2/(2*g)
                logs[j] += N[i]*P[i][j]; logs[i] -= N[i]*P[i][j]
    ok += left == bound and not any(logs.values())
print(f'remark: identity exact at {ok} of {T} networks, {asym} of them with one-way or unequal flows')
assert ok == T

n = 3; la, be, mu, nu, ga, al, D = sp.symbols('Lambda beta mu nu gamma alpha d', positive=True)
S, I, Rr = (sp.symbols(f'{a}:{n}', positive=True) for a in 'SIR'); w = {(0, 1): sp.Symbol('w01'), (0, 2): sp.Symbol('w02'), (1, 2): sp.Symbol('w12')}
om = lambda a, b: w[min(a, b), max(a, b)]; lap = lambda u, k: sum((u[j] - u[k])*om(j, k) for j in range(n) if j != k)
R0 = be*la/(mu*(ga + mu + al)); den = be*(ga*mu + (mu + nu)*(al + mu))
Ss, Is, Rs = la/(mu*R0), mu*(mu + nu)*(ga + al + mu)*(R0 - 1)/den, ga*mu*(ga + al + mu)*(R0 - 1)/den
rhs = lambda k, s, i, r: (la - be*s*i - mu*s + nu*r, be*s*i - (ga + mu + al)*i, ga*i - (mu + nu)*r)
print('Liu and Tian: printed equilibrium is one:', [sp.simplify(e) for e in rhs(0, Ss, Is, Rs)])
se, ie, re = sp.symbols('Se Ie Re', positive=True)      # equilibrium, used through its equations
sub = {la: be*se*ie + mu*se - nu*re}; rel = {se: (ga + mu + al)/be, re: ga*ie/(mu + nu)}
Lp = 0; form = 0; move = 0
for k in range(n):
    f = [e.subs(sub) + D*lap(u, k) for e, u in zip(rhs(k, S[k], I[k], Rr[k]), (S, I, Rr))]
    s, i, r = S[k] - se, I[k] - ie, Rr[k] - re; c = al + 2*mu
    Lp += (s + i + r)*sum(f) + c/be*(1 - ie/I[k])*f[1] + c/ga*r*f[2]
    form += -mu*(s + r)**2 - (mu + al)*i**2 - c*(mu + nu)/ga*r**2
for (a, b), ww in w.items():
    tot = lambda k: S[k] + I[k] + Rr[k]
    move += -D*ww*((tot(a) - tot(b))**2 + c/be*ie*(I[a] - I[b])**2/(I[a]*I[b]) + c/ga*(Rr[a] - Rr[b])**2)
print("Liu and Tian: L' - [ -mu(s+r)^2 - (mu+alpha)i^2 - (alpha+2mu)(mu+nu)/gamma r^2 + movement terms <= 0 ] =", sp.simplify(sp.together((Lp - form - move).subs(rel))))
