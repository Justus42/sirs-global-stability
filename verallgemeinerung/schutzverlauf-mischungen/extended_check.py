"""Exact part of the proof in ERWEITERUNG.md (R0 <= 10). Standard library only, all arithmetic with fractions.

Every inequality is a polynomial p >= 0 on a box. It is proved by Bernstein coefficients: if all of them are >= 0 on a box and
not all are zero on a face, p > 0 there except at most at corners. Boxes are halved until this holds.
"""
from fractions import Fraction as F
from math import comb

class P:
    """polynomial in two variables x, y"""
    def __init__(s, c): s.c = {k: F(v) for k, v in c.items() if v}
    def __add__(s, o):
        o = pol(o); r = dict(s.c)
        for k, v in o.c.items(): r[k] = r.get(k, 0) + v
        return P(r)
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.c.items()})
    def __sub__(s, o): return s + (-pol(o))
    def __rsub__(s, o): return pol(o) - s
    def __mul__(s, o):
        o = pol(o); r = {}
        for (i, j), v in s.c.items():
            for (k, l), w in o.c.items(): r[i+k, j+l] = r.get((i+k, j+l), 0) + v*w
        return P(r)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = P({(0, 0): 1})
        for _ in range(n): r = r*s
        return r
    def matrix(s):
        n = max(i for i, _ in s.c); m = max(j for _, j in s.c)
        return [[s.c.get((i, j), F(0)) for j in range(m+1)] for i in range(n+1)]
def pol(o): return o if isinstance(o, P) else P({(0, 0): o})
x, y = P({(1, 0): 1}), P({(0, 1): 1})

def divide_x(p):
    k = min(i for i, _ in p.c); return P({(i-k, j): v for (i, j), v in p.c.items()}), k
def divide_1mx(p):
    """largest k with (1-x)^k | p, and the quotient"""
    k = 0
    while True:
        m = p.matrix(); n = len(m)-1; q = {}
        for j in range(len(m[0])):
            acc = F(0)
            for i in range(n+1): acc += m[i][j]; q[i, j] = acc       # p/(1-x): partial sums
            if acc: return p, k
        p = P(q); k += 1

def transpose(c): return [list(r) for r in zip(*c)]
def line(c, a, b):
    """Bernstein coefficients on [a,b] of the polynomial with coefficients c"""
    n = len(c)-1; c = list(c)
    for i in range(n+1):
        for j in range(n-1, i-1, -1): c[j] += a*c[j+1]
    c = [v*(b-a)**i for i, v in enumerate(c)]
    return [sum(F(comb(i, k), comb(n, k))*c[k] for k in range(i+1)) for i in range(n+1)]
def bern(m, bx):
    a, b, c, d = bx
    return [line(r, c, d) for r in transpose([line(r, a, b) for r in transpose(m)])]
def good(B):
    faces = [B[0], B[-1], [r[0] for r in B], [r[-1] for r in B]]
    return all(v >= 0 for r in B for v in r) and all(any(f) for f in faces)
def prove(p, bx, depth=8):
    """list of boxes on which p is proved, or None"""
    m = p.matrix(); bx = tuple(map(F, bx)); B = bern(m, bx)
    if good(B): return [bx]
    if depth == 0 or min(B[0][0], B[0][-1], B[-1][0], B[-1][-1]) < 0: return None
    a, b, c, d = bx; e, f = (a+b)/2, (c+d)/2; opts = []
    for S in ([(a, e, c, d), (e, b, c, d)], [(a, b, c, f), (a, b, f, d)]):
        if c == d and S[0][3] != d: continue
        opts.append((sum(good(bern(m, z)) for z in S), S))
    for _, S in sorted(opts, key=lambda o: -o[0])[:1]:
        L = [prove(p, z, depth-1) for z in S]
        if all(L): return L[0]+L[1]
    return None

def zeros(p, r):
    at = lambda u, v: sum(c*u**i*v**j for (i, j), c in p.c.items())
    return sorted({(u, v) for a, b, c, d in r for u in (a, b) for v in (c, d) if at(u, v) == 0})
def report(name, p, bx, want=True):
    r = prove(p, bx); m = p.matrix()
    if r and zeros(p, r): name += ' (0 only at %s)' % ', '.join('(%s,%s)' % z for z in zeros(p, r))
    print('%-60s %s  degree (%d,%d), boxes %s' % (name, 'proved' if r else 'NOT proved', len(m)-1, len(m[0])-1,
          '; '.join('[%s,%s]x[%s,%s]' % z for z in r) if r else '-'))
    assert bool(r) == want, name

# ---- case 2 (T2): x = q, y = beta/q --------------------------------------------------------------------------------
def case2(lN, lD, w=F(3, 20), K=9):
    q, b = x, x*y; r = q-b; s = 1+q; n = 3+b; A = 5*r; Z = 12+6*r
    M = q*q*n*Z**2 - b*b*s*Z**2 - (2*A*Z-A*A)*r*s*n + K*A*A*s*n
    return divide_x(4*(lN*s-q*lD)*s*n*Z**2*(b*(3-w*n)*Z**2+K*A*A*n) - lD*M*M)[0]
# ln(1+q) >= 3q(2+q)/(6+6q+q^2);  ln(1+q) >= 1.098 + 3z(2+z)/(6+6z+z^2), z = (q-2)/3
low = (3*x*(2+x), 6+6*x+x*x)
def high(l0):
    a, b = 3*(x-2)*(4+x), 54+18*(x-2)+(x-2)**2
    return l0*b+a, b

# ---- case 3 (P): x = t = sqrt(s), y = h/d; l = (1-t)(1+5t)/(t(2+t)) - d >= -ln s - d -------------------------------------
t = x; d = 1-t*t; lam = (1-t)*(1+5*t) - d*t*(2+t); tt = t*(2+t)         # l = lam/tt
def case3a(w=F(3, 20), K=9):
    """4(d^2/s+w c)(w c+h^2/K) >= (2 w c+h^2/K+c^2/16+l)^2, times t^2 (2+t)^2"""
    h = y*d; c = d-h
    p = 4*(d*d+w*c*t*t)*(w*c+h*h*F(1, K))*(2+t)**2 - ((2*w*c+h*h*F(1, K)+c*c*F(1, 16))*tt+lam)**2
    return divide_1mx(p)
def case3b(w=F(3, 20)):
    """4(d^2/s+w d) w d >= (2 w d+d^2/7+l)^2, times t^2 (2+t)^2"""
    return divide_1mx(4*(d*d+w*d*t*t)*w*d*(2+t)**2 - ((2*w*d+d*d*F(1, 7))*tt+lam)**2)
def case3c(r=F(3), K=9):
    """2/(r t) - 1/K >= l/d^2 with r = sqrt K, times t (2+t) d^2"""
    return divide_1mx((2/r - t*F(1, K))*(2+t)*d*d - lam)

if __name__ == '__main__':
    b = x
    G = F(153, 20)-F(3, 20)*b+F(1, 10)*b*b
    report('case 1: G > 0', G, (0, 9, 0, 0))
    report('case 1, q = 0: beta < 2 G', 2*G-b, (0, 9, 0, 0))
    report('case 1, q = 1.4 beta', (2+F(7, 10)*b)*G-F(256, 25)*b, (0, 9, 0, 0))
    assert F(23, 10) > F(9, 10)+F(81, 100)*(F(1, 2)+F(9, 8)); print('case 1: value at q = 9 of the bound for ln(1+q): ok (uses ln 10 > 2.3)')
    report('case 2: kappa >= (1-a)^2', divide_x(3*(12+F(12, 5)*b)**2-(3+b)*(12+F(2, 5)*b)**2)[0], (0, 9, 0, 0))
    report('case 2, q in [0,2]', case2(*low), (0, 2, 0, F(5, 7)))
    report('case 2, q in [2,9]', case2(*high(F(1098, 1000))), (2, 9, 0, F(5, 7)))
    for nm, (p, k) in (('case 3, 0 <= h <= d', case3a()), ('case 3, h < 0', case3b()), ('case 3, h > d', case3c())):
        report(nm+', divided by (1-t)^%d' % k, p, (0, 1, 0, 1 if 'h <= d' in nm else 0))
    print('controls: these must fail')
    report('case 2 with 12 instead of 9', case2(*high(F(1098, 1000)), K=12), (2, 9, 0, F(5, 7)), False)
    report('case 2 with kappa_2 = 1/4', case2(*high(F(1098, 1000)), w=F(1, 4)), (2, 9, 0, F(5, 7)), False)
    report('case 3, 0 <= h <= d, with kappa_2 = 1/10', case3a(w=F(1, 10))[0], (0, 1, 0, 1), False)
    report('case 3, h > d, with 16 instead of 9', case3c(F(4), 16)[0], (0, 1, 0, 0), False)
