"""Independent exact check of examples C and D (two variants, waning immunity).

Pure rational arithmetic (fractions.Fraction), standard library only.
Written before the author's programs were opened.
"""
from fractions import Fraction as F

EX = {
 'D': dict(T=F(100), W=[[3,1,1],[0,2,4],[3,0,1]], M=[[2,6,0],[0,5,2],[1,0,0]],
           x=['1/6','1/6','1/3'], u=['4/1212','6/1212','6/1212'], v=['6/1212','4/1212','2/1212']),
 'C': dict(T=F(1000), W=[['2.994','0.018'],['0.01','1.47']], M=[['0','5.4'],['0.002','1.4964']],
           x=['1/3','2/3'], u=['1/6006','1/18018'], v=['1/2002','5/18018']),
}
fr = lambda A: [[F(a) for a in r] for r in A]
mv = lambda A, x: [sum(a*b for a, b in zip(r, x)) for r in A]
mm = lambda A, B: [[sum(r[k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for r in A]

def irreducible(A):
    n = len(A)
    for s in range(n):
        seen, todo = {s}, [s]
        while todo:
            i = todo.pop()
            for j in range(n):
                if A[i][j] != 0 and j not in seen: seen.add(j); todo.append(j)
        if len(seen) < n: return False
    return True

def charpoly(A):
    """Faddeev-LeVerrier, coefficients from the leading one down."""
    n = len(A); c = [F(1)]; Mk = [[F(0)]*n for _ in range(n)]
    for k in range(1, n+1):
        Mk = mm(A, Mk)
        for i in range(n): Mk[i][i] += c[-1]
        c.append(-sum(mm(A, Mk)[i][i] for i in range(n))/k)
    return c

def routh(c):
    """Number of roots with positive real part; raises in the singular case
    (which includes every polynomial with a root on the imaginary axis)."""
    n = len(c)-1
    a, b = list(c[0::2]), list(c[1::2])
    first = [a[0]]
    for _ in range(n):
        if not b or b[0] == 0: raise ArithmeticError('singular Routh array')
        first.append(b[0]); q = a[0]/b[0]
        nxt = [(a[i+1] if i+1 < len(a) else 0) - q*(b[i+1] if i+1 < len(b) else 0)
               for i in range(max(len(a), len(b))-1)]
        a, b = b, nxt
    return sum(1 for p, q in zip(first, first[1:]) if p*q < 0), first

def rem(a, b):
    a = list(a)
    while len(a) >= len(b):
        q = a[0]/b[0]
        for i in range(len(b)): a[i] -= q*b[i]
        a.pop(0)
    while a and a[0] == 0: a.pop(0)
    return a

def sturm_positive(c):
    """Number of distinct real roots in (0, infinity); c(0) != 0."""
    n = len(c)-1
    ch = [list(c), [a*(n-i) for i, a in enumerate(c[:-1])]]
    while True:
        r = rem(ch[-2], ch[-1])
        if not r: break
        s = abs(r[0]); ch.append([-a/s for a in r])
    def var(v):
        v = [t for t in v if t != 0]; return sum(1 for p, q in zip(v, v[1:]) if p*q < 0)
    return var([p[-1] for p in ch]) - var([p[0] for p in ch]), len(ch[-1]) == 1

def jac_full(W, M, d, x, u, v):
    n = len(x); J = [[F(0)]*(4*n) for _ in range(4*n)]
    Wu, Mv = mv(W, u), mv(M, v)
    for i in range(n):
        for j in range(n):
            J[i][j] += x[i]*W[i][j]; J[n+i][n+j] += x[i]*M[i][j]
        for b in range(4): J[i][b*n+i] -= Wu[i]; J[n+i][b*n+i] -= Mv[i]
        J[i][i] -= 1; J[n+i][n+i] -= 1
        J[2*n+i][i] += 1; J[2*n+i][2*n+i] -= d
        J[3*n+i][n+i] += 1; J[3*n+i][3*n+i] -= d
    return J

def jac_sis(W, M, x, u, v):
    n = len(x); J = [[F(0)]*(2*n) for _ in range(2*n)]
    Wu, Mv = mv(W, u), mv(M, v)
    for i in range(n):
        for j in range(n):
            J[i][j] += x[i]*W[i][j]; J[n+i][n+j] += x[i]*M[i][j]
        for b in range(2): J[i][b*n+i] -= Wu[i]; J[n+i][b*n+i] -= Mv[i]
        J[i][i] -= 1; J[n+i][n+i] -= 1
    return J

def below_above_one(A):
    """Rational z>0 with A z > z componentwise proves spectral radius > 1."""
    z = [F(1)]*len(A)
    for _ in range(200):
        y = mv(A, z); y = [a+b for a, b in zip(y, z)]; m = max(y)
        z = [F(round(a/m*10**6), 10**6) for a in y]
        if min(z) > 0 and all(a > b for a, b in zip(mv(A, z), z)): return z
    return None

def single(A, D=10**7):
    """Infected share s = 1-x with one variant: s = As/(1+As).
    The map G is increasing and strictly concave with one positive fixed point s*.
    lo <= G(lo) gives lo <= s*, hi >= G(hi) gives s* <= hi."""
    G = lambda s: [a/(1+a) for a in mv(A, s)]
    s = [F(1)]*len(A)
    for _ in range(3000): s = [F(int(a*D*1000), D*1000) for a in G(s)]
    lo, hi = [a-F(1, D) for a in s], [a+F(1, D) for a in s]
    e = below_above_one(A); assert e
    # tilt the box along s so that both inequalities are strict
    for k in range(3, 9):
        t = F(1, 10**k)
        L, H = [a*(1-t) for a in s], [a*(1+t) for a in s]
        if all(a < b for a, b in zip(L, G(L))) and all(a > b for a, b in zip(H, G(H))): lo, hi = L, H
    assert all(a < b for a, b in zip(lo, G(lo))) and all(a > b for a, b in zip(hi, G(hi)))
    return lo, hi

if __name__ == '__main__':
  for name, e in EX.items():
    W, M, T = fr(e['W']), fr(e['M']), e['T']; d = 1/T
    x, u, v = ([F(a) for a in e[k]] for k in 'xuv'); n = len(x)
    print('=== example', name)
    print('1 irreducible W, M:', irreducible(W), irreducible(M))
    for nm, A in (('W', W), ('M', M)):
        z = below_above_one(A); print('1 R0 > 1 for', nm, ':', z is not None, [str(a) for a in z])
    p, q = [T*a for a in u], [T*a for a in v]
    r = [x[i]*mv(W,u)[i]-u[i] for i in range(n)] + [x[i]*mv(M,v)[i]-v[i] for i in range(n)] \
        + [1-u[i]-v[i]-p[i]-q[i]-x[i] for i in range(n)]
    print('2 equilibrium residual zero:', all(a == 0 for a in r))
    c = charpoly(jac_full(W, M, d, x, u, v))
    k, col = routh(c); s, sqfree = sturm_positive(c)
    print('3 degree', len(c)-1, ' c0 != 0:', c[-1] != 0, ' roots with Re>0:', k, ' positive real roots:', s, ' squarefree:', sqfree)
    U, V = [(1+T)*a for a in u], [(1+T)*a for a in v]
    r = [x[i]*mv(W,U)[i]-U[i] for i in range(n)] + [x[i]*mv(M,V)[i]-V[i] for i in range(n)] + [1-U[i]-V[i]-x[i] for i in range(n)]
    c2 = charpoly(jac_sis(W, M, x, U, V)); k2, _ = routh(c2)
    print('4 no immunity: residual zero:', all(a == 0 for a in r), ' u,v =', [str(a) for a in U+V], ' roots with Re>0:', k2, 'of', len(c2)-1)
    for A, B, t in ((W, M, 'M into W'), (M, W, 'W into M')):
        lo, hi = single(A)
        xl = [1-a for a in hi]; xh = [1-a for a in lo]
        z = below_above_one([[xl[i]*B[i][j] for j in range(n)] for i in range(n)])
        print('5', t, ': x in', [(float(a), float(b)) for a, b in zip(xl, xh)], ' radius > 1:', z is not None)
        if z:
            low = min(sum(xl[i]*B[i][j]*z[j] for j in range(n))/z[i] for i in range(n)); print('   exact lower bound', float(low))
