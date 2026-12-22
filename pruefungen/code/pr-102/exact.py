"""Independent exact check (sympy) of the formulas in verallgemeinerung/ohne-ordnung/SATZ.md.

Method differs from the author's symbolic.py. The states come from the resolvent of the linear system, and the
quadratic identities are checked as identities between two-variable polynomials: xi_i xi_j <-> (u^i w^j + u^j w^i)/2,
d/dt <-> (u + w). Every block has a control that must be False."""
import sympy as sp

mS, mI, mR, g, d, nu = sp.symbols('muS muI muR gamma delta nu', positive=True)
s, u, w, eps = sp.symbols('s u w epsilon')
a, r, e = mS + nu, g + mI, d + mR
L, M, k = r*e - g*d, a*e - d*nu, r + e
B = e*M + a*r**2 + g*d*(r + a + e)
ok = lambda x: sp.expand(sp.together(x)) == 0 or sp.simplify(x) == 0
show = lambda text, *v: print(f'{text}:', *v)


def qdf(H):                                             # symmetric matrix H on (xi0, xi1, ...) -> polynomial in u, w
    n = H.shape[0]
    return sum(H[i, j]*u**i*w**j for i in range(n) for j in range(n))


def product(P, Q):                                      # P(d/dt)xi * Q(d/dt)xi
    f = lambda p, v: p.subs(s, v)
    return (f(P, u)*f(Q, w) + f(P, w)*f(Q, u))/2


# --- open city -------------------------------------------------------------------------------------------------
A = sp.Matrix([[-a, 0, d], [0, -r, 0], [nu, g, -e]])
D = sp.expand((s*sp.eye(3) - A).det())
num = (s*sp.eye(3) - A).adjugate()*sp.Matrix([-1, 1, 0])   # numerators of x, y, z over D for input J
N = s**2 + k*s + L
show('open (2): resolvent numerators equal the text', ok(num[0] + N), ok(num[1] - (s**2 + (a + e)*s + M)),
     ok(num[2] - ((g - nu)*s + g*a - nu*r)))
c0, c1, c2 = (D.coeff(s, i) for i in range(3))
show('open: d2 = r+a+e, d1 = M+r(a+e), d0 = rM, D = (s+r)((s+a)(s+e)-delta nu)', ok(c2 - (r + a + e)), ok(c1 - M - r*(a + e)),
     ok(c0 - r*M), ok(D - (s + r)*((s + a)*(s + e) - d*nu)))
show('d2-k = a, d1 k - d2 L - d0 = B, k^2-2L = r^2+e^2+2 gamma delta', ok(c2 - k - a), ok(c1*k - c2*L - c0 - B),
     ok(k**2 - 2*L - r**2 - e**2 - 2*g*d))
S = sp.Matrix([[(c1*L + c0*k)/2, (c2*L + c0)/2, L/2], [(c2*L + c0)/2, (c2*k + c1 - L)/2, k/2], [L/2, k/2, sp.Rational(1, 2)]])
K = sp.Matrix([[k*L, L, 0], [L, k, 0], [0, 0, 0]])
Q3 = a*u**2*w**2 + B*u*w + r*L*M
show('open (3)', ok(product(D, N) - (u + w)*qdf(S) - Q3))
Q4 = (a - eps)*u**2*w**2 + (B - eps*(r**2 + e**2 + 2*g*d))*u*w + r*L*M - eps*L**2
show('open (4)', ok(product(D, N) - eps*product(N, N) - (u + w)*qdf(S - eps*K) - Q4))
show('control (4) with +eps K must be False', ok(product(D, N) - eps*product(N, N) - (u + w)*qdf(S + eps*K) - Q4))
show('L, M positive sums:', sp.expand(L), '|', sp.expand(M))

# --- closed city, z = 1 - x - y --------------------------------------------------------------------------------
A = sp.Matrix([[-(d + nu), -d], [0, -g]])
D = sp.expand((s*sp.eye(2) - A).det()); num = (s*sp.eye(2) - A).adjugate()*sp.Matrix([-1, 1])
N = s + g + d
show('closed: numerators, D', ok(num[0] + N), ok(num[1] - (s + d + nu)), ok(D - s**2 - (g + d + nu)*s - g*(d + nu)))
S = sp.Matrix([[(g*(d + nu) + (g + d)*(g + d + nu))/2, (g + d)/2], [(g + d)/2, sp.Rational(1, 2)]])
show('closed (6)', ok(product(D, N) - (u + w)*qdf(S) - nu*u*w - (g + d)*g*(d + nu)))
show('control (6) with half of the last term must be False', ok(product(D, N) - (u + w)*qdf(S) - nu*u*w - (g + d)*g*(d + nu)/2))
show('closed: det of 2S =', sp.factor((2*S).det()))

# --- (L) -------------------------------------------------------------------------------------------------------
X, Y, Z, J = sp.symbols('X Y Z J')
dx, dy, dz = -a*X + d*Z - J, J - r*Y, g*Y + nu*X - e*Z
show('(L) open', ok(dx + dy - (-a*(X + Y) + d*Z + (a - r)*Y)), ok(dz - (nu*(X + Y) - e*Z + (g - nu)*Y)))
show('(L) closed', ok(g*Y + nu*(-Y - Z) - d*Z - (-(d + nu)*Z + (g - nu)*Y)))

# --- Satz 1 ----------------------------------------------------------------------------------------------------
x, F, x0 = sp.symbols('x F x0', positive=True)
show('Satz 1: x~J/x0 - x~F = x~^2 F/x0', ok((x - x0)*x*F/x0 - (x - x0)*F - (x - x0)**2*F/x0))

# --- (8), (9) --------------------------------------------------------------------------------------------------
p, v, f, Js, xs, Jv = sp.symbols('p v phi Jstar xstar J', positive=True)
h = lambda q: q - 1 - sp.log(q)
Gd = (1 - 1/v)*(Js*p*f - Js*v)                                 # G(y)' with J = J* p phi (one neighbour; the sum is linear)
gap = Js*(p*f/v - 1 - sp.log(p) - sp.log(f) + sp.log(v))       # >= 0
rhs8 = Js*(h(f) - h(v)) - (Js*sp.log(p) + Js*p*f*(1/p - 1))
show('(8): G(y)\' = right side - gap', sp.simplify(sp.expand_log(Gd - rhs8 + gap, force=True)) == 0)
show('(9)', sp.simplify(Js*sp.log(p) + Jv*(1/p - 1) + (Jv - Js)*(p - 1) - Jv*(p - 1)**2/p + Js*h(p)) == 0)
Kp = sp.symbols('K', positive=True)
Uprime = -(p - 1)**2/p                                          # x* dU/dx, times x' = K - a x - J
loss = -(Uprime*(Kp - a*p*xs - Jv)) + Jv*(p - 1)**2/p
show('U cancels J(p-1)^2/p; remainder x*(p-1)^2 (K/(x*p) - a)', ok(loss - xs*(p - 1)**2*(Kp/(xs*p) - a)))
show('control: opposite sign of U must be False', ok(Uprime*(Kp - a*p*xs - Jv) + Jv*(p - 1)**2/p - xs*(p - 1)**2*(Kp/(xs*p) - a)))

# --- b(p) ------------------------------------------------------------------------------------------------------
show('derivatives of the two h-bounds', ok(sp.diff((p - 1)**2/(1 + p) - h(p), p) - (p - 1)**2/(p*(1 + p)**2)),
     ok(sp.diff((p - 1)**2/(2*p) - h(p), p) + (1 - p)**2/(2*p**2)))
E, Fs, P, al = sp.symbols('E Fs P a')
q = (E - al)*p*(1 + p) + al*P*(1 + p) - Fs*p
show('q(p) = p(1+p)(E + aP/p - a - F/(1+p)), q(1), q(P)', ok(q - p*(1 + p)*(E + al*P/p - al - Fs/(1 + p))),
     ok(q.subs(p, 1) - 2*(E - al + al*P) + Fs), ok(q.subs(p, P) - P*(E*(1 + P) - Fs)))

# --- equilibrium, corollaries ----------------------------------------------------------------------------------
xx, yy = sp.symbols('x y'); zz = (g*yy + nu*xx)/e
sol = sp.solve(mS*(1 - xx) - nu*xx + d*zz - r*yy, xx)[0]
show('x* = x0 - T y*, T = L/M; mu_S/(a x0) = M/(ae)', ok(sol - (mS*e/M - L/M*yy)), ok(mS/(a*mS*e/M) - M/(a*e)))
n0 = lambda f: f.subs(nu, 0)
show('nu = 0: rM/L - a = a gamma delta/L; B - a(...) = gamma delta (r+e-a)', ok(n0(r*M/L - a - a*g*d/L)),
     ok(n0(B - a*(r**2 + e**2 + 2*g*d) - g*d*(r + e - a))))
zs = sp.symbols('zstar'); Fstar = (mS*(1 - xs) + d*zs)/xs
show('nu = 0: x*(F* - muS(1+1/x*)) = delta z* - 2 muS x*', ok(xs*(Fstar - mS*(1 + 1/xs)) - (d*zs - 2*mS*xs)))
