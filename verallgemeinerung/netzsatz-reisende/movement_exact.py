"""People move around a ring of n cities, all at the same rate M, whatever their state (SIRS, gamma = 1, infection only
inside a city). y_i is given as an exact fraction, z_i, x_i and beta_i follow exactly. Then the number of eigenvalues with
positive real part is determined twice: Routh scheme in exact fractions, and enclosures of all eigenvalues (Arb)."""
from fractions import Fraction as Q
from flint import fmpq, fmpq_mat, acb_mat, acb, arb, ctx
def build(ys, d, M):
    n = len(ys); c = M/(d+M); z = [sum(c**k*ys[-k % n] for k in range(n))/(d+M)/(1-c**n)]
    for i in range(1, n): z.append((ys[i]+M*z[-1])/(d+M))
    x = [1-a-b for a, b in zip(ys, z)]
    return x, z, [(ys[i]-M*(ys[i-1]-ys[i]))/(x[i]*ys[i]) for i in range(n)]
def check(name, ys, d, M):
    n = len(ys); x, z, b = build(ys, d, M); y = ys
    assert min(x+z+ys+b) > 0
    for i in range(n):
        assert -b[i]*x[i]*y[i]+d*z[i]+M*(x[i-1]-x[i]) == 0 == b[i]*x[i]*y[i]-y[i]+M*(y[i-1]-y[i])
    A = [[Q(0)]*(2*n) for _ in range(2*n)]                    # variables x, y; z = 1 - x - y
    for i in range(n):
        A[i][i] += -b[i]*y[i]-d-M; A[i][n+i] += -b[i]*x[i]-d; A[i][(i-1) % n] += M
        A[n+i][i] += b[i]*y[i]; A[n+i][n+i] += b[i]*x[i]-1-M; A[n+i][n+(i-1) % n] += M
    f = lambda q: fmpq(q.numerator, q.denominator)
    p = fmpq_mat(2*n, 2*n, [f(e) for r in A for e in r]).charpoly()
    co = [p[k] for k in range(2*n, -1, -1)]; r1 = co[0::2]; r2 = co[1::2]; r2 += [fmpq(0)]*(len(r1)-len(r2)); col = [r1[0], r2[0]]
    for _ in range(2*n-1):
        r1, r2 = r2, [(r2[0]*r1[k+1]-r1[0]*r2[k+1])/r2[0] for k in range(len(r1)-1)]+[fmpq(0)]; col.append(r2[0])
    assert all(c != 0 for c in col); routh = sum((a > 0) != (c > 0) for a, c in zip(col, col[1:]))
    ctx.prec = 400
    ev = acb_mat(2*n, 2*n, [acb(arb(f(e))) for r in A for e in r]).eig(algorithm='rump')
    arbc = sum(bool(e.real > 0) for e in ev); assert all(bool(e.real > 0) or bool(e.real < 0) for e in ev)
    ctx.prec = 53; top = max(ev, key=lambda e: float(e.real.mid()))
    print(f"{name}: unstable eigenvalues, Routh {routh}, enclosures {arbc}; leading {float(top.real.mid()):.6f} +- {abs(float(top.imag.mid())):.6f} i")
    print("   beta =", [round(float(v), 4) for v in b])
E6 = lambda l, k=6: [Q(v, 10**k) for v in l]
check('5 cities', E6([209, 3573, 7836, 8373, 1677], 7), Q(69, 100000), Q(1415, 10000))
check('20 cities', E6([909, 3203, 5836, 6680, 5619, 3817, 2217, 1147, 547, 250, 113, 52, 26, 14, 9, 8, 8, 13, 35, 155]), Q(23, 10000), Q(369, 1000))
check('control, 5 equal cities', [Q(1, 700)]*5, Q(23, 10000), Q(369, 1000))
