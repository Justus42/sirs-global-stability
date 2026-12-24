"""Second, independent exact check (no code shared with exakt.py). Integer/Fraction arithmetic only.
Two-variant SIRS city network, full cross-immunity, recovery rate 1 and the same waning rate d = 1/T for everybody.
State: u_i, v_i, r_i (all immune, both variants), x_i = 1-u_i-v_i-r_i.
 u' = x (W u) - u,  v' = x (M v) - v,  r' = u + v - d r
Steps, each exact:
 1. equilibrium: residuals are zero, all shares positive
 2. characteristic polynomial by interpolation of det(z I - J), J by exact differentiation of the quadratic field
 3. a root with positive real part: for a polynomial p of degree N, some root lies within N |p(z)/p'(z)| of z.
    With a rational point z it is enough that Re z > 0 and (Re z)^2 |p'(z)|^2 > N^2 |p(z)|^2; the root is not real if also
    (Im z)^2 |p'(z)|^2 > N^2 |p(z)|^2.
 4. both invasion numbers > 1: a rational strict supersolution S of the one-variant problem bounds the susceptibles
    from below by 1-S; a positive vector y with (1-S)(M y) > y then gives a spectral radius > 1."""
from fractions import Fraction as Q

def field(W, M, d, s):
    n = len(W); u, v, r = s[:n], s[n:2*n], s[2*n:]
    x = [1 - u[i] - v[i] - r[i] for i in range(n)]
    dot = lambda A, i, y: sum((A[i][j]*y[j] for j in range(n)), Q(0))
    return ([x[i]*dot(W, i, u) - u[i] for i in range(n)] + [x[i]*dot(M, i, v) - v[i] for i in range(n)]
            + [u[i] + v[i] - d*r[i] for i in range(n)])

def jac(W, M, d, s):                      # the field is quadratic: central difference with step 1 is exact
    N = len(s); cols = []
    for j in range(N):
        p = list(s); q = list(s); p[j] += 1; q[j] -= 1
        cols.append([(a - b)/2 for a, b in zip(field(W, M, d, p), field(W, M, d, q))])
    return [[cols[j][i] for j in range(N)] for i in range(N)]

def det(A):
    A = [list(r) for r in A]; n = len(A); D = Q(1)
    for k in range(n):
        p = next((i for i in range(k, n) if A[i][k] != 0), None)
        if p is None: return Q(0)
        if p != k: A[k], A[p] = A[p], A[k]; D = -D
        D *= A[k][k]
        for i in range(k+1, n):
            f = A[i][k]/A[k][k]
            if f: A[i] = [a - f*b for a, b in zip(A[i], A[k])]
    return D

def interpolate(J):
    N = len(J); xs = [Q(k) for k in range(N+1)]
    ys = [det([[(z if i == j else 0) - J[i][j] for j in range(N)] for i in range(N)]) for z in xs]
    c = list(ys)                          # Newton divided differences
    for k in range(1, N+1):
        for i in range(N, k-1, -1): c[i] = (c[i] - c[i-1])/(xs[i] - xs[i-k])
    p = [c[N]]                            # to monomials, highest power first
    for k in range(N-1, -1, -1):
        p = p + [Q(0)]
        q = [Q(0)]*len(p)
        for i in range(len(p)-1): q[i+1] += -xs[k]*p[i]
        p = [a + b for a, b in zip(p, q)]; p[-1] += c[k]
    assert p[0] == 1 and len(p) == N+1
    return p

def ev(p, z):                             # Horner with Gaussian rationals, value and derivative
    a = (Q(0), Q(0)); b = (Q(0), Q(0)); mul = lambda s, t: (s[0]*t[0]-s[1]*t[1], s[0]*t[1]+s[1]*t[0])
    for c in p:
        b = mul(b, z); b = (b[0]+a[0], b[1]+a[1]); a = mul(a, z); a = (a[0]+c, a[1])
    return a, b

def unstable(p, start, steps=60):
    z = complex(*start); f = [float(c) for c in p]
    for _ in range(steps):                # float Newton only to guess z
        v = w = 0j
        for c in f: w = w*z + v; v = v*z + c
        z -= v/w
    z = (Q(round(z.real*10**14), 10**14), Q(round(z.imag*10**14), 10**14)); a, b = ev(p, z); N = len(p)-1
    A = a[0]**2 + a[1]**2; B = b[0]**2 + b[1]**2
    return z, z[0] > 0 and z[0]**2*B > N*N*A, z[1]**2*B > N*N*A

def supersolution(A, D, k=4000):          # shares S for x = 1 - S, one variant alone; D = 1+T scales out of S
    n = len(A); s = [0.999]*n
    for _ in range(k): s = [f/(1+f) for f in (sum(float(A[i][j])*s[j] for j in range(n)) for i in range(n))]
    S = [Q(round(z*(1+1e-7)*10**12), 10**12) for z in s]
    assert all(S[i] < 1 and (1-S[i])*sum(A[i][j]*S[j] for j in range(n)) < S[i] for i in range(n)); return S

def invades(A, S, k=4000):
    n = len(A); y = [1.0]*n
    for _ in range(k):
        y = [float(1-S[i])*sum(float(A[i][j])*y[j] for j in range(n)) + y[i] for i in range(n)]; m = max(y); y = [t/m for t in y]
    y = [Q(round(t*10**12), 10**12) for t in y]
    return min((1-S[i])*sum(A[i][j]*y[j] for j in range(n))/y[i] for i in range(n))

def check(name, W, M, T, u, v, start):
    q = lambda R: [[Q(z) for z in r] for r in R]
    W, M, d = q(W), q(M), Q(1, T); u = [Q(z) for z in u]; v = [Q(z) for z in v]; r = [T*(a+b) for a, b in zip(u, v)]
    s = u + v + r; assert all(z == 0 for z in field(W, M, d, s)), name
    x = [1-a-b-c for a, b, c in zip(u, v, r)]; assert min(s+x) > 0
    p = interpolate(jac(W, M, d, s)); z, pos, osc = unstable(p, start)
    i1 = invades(W, supersolution(M, 1+T)); i2 = invades(M, supersolution(W, 1+T))
    print(name, '| x =', [str(t) for t in x], '| root near', float(z[0]), float(z[1]), 'i | Re > 0 certified:', pos, '| not real:', osc,
          '| invasion numbers >=', float(i1), float(i2), '| > 1 certified:', i1 > 1, i2 > 1)
    return p

if __name__ == '__main__':
    # two cities, everything identical except the contact matrices
    check('C  (2 cities, T=1000)', [['2.994', '0.018'], ['0.01', '1.47']], [['0', '5.4'], ['0.002', '1.4964']], 1000,
          ['1/6006', '1/18018'], ['1/2002', '5/18018'], (4e-4, 2.7e-2))
    # three cities, small integers
    k = 12*101
    check('D  (3 cities, T=100)', [[3, 1, 1], [0, 2, 4], [3, 0, 1]], [[2, 6, 0], [0, 5, 2], [1, 0, 0]], 100,
          [Q(4, k), Q(6, k), Q(6, k)], [Q(6, k), Q(4, k), Q(2, k)], (5e-3, 2e-2))
