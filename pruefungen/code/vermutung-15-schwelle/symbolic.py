"""Exact checks (sympy) of every formula in Section 2 of vermutung-15-schwelle/SATZ.md, written from the four model equations.

q is free (0 <= q <= 1): bA = (1-q) r/x*, bI = q r a*/(x* y*).  Nothing is taken from the author's programs.
"""
import sympy as sp

al, ka, ga, de, mu, nu = P = sp.symbols('alpha kappa gamma delta mu nu', positive=True)
xs, as_, q, s, e, v = sp.symbols('xs as q s e v', positive=True)
bad = 0


def check(name, expr):
    global bad
    ok = sp.simplify(expr) == 0
    bad += not ok
    print('ok  ' if ok else 'FAIL', name)


A, r, g = mu + nu + de, al + ka + mu, ga + mu
T, G = (al + ka + mu + de + de * al / g) / A, 1 + (al + ka - nu) / g
X0 = (mu + de) / A

# equilibrium, for arbitrary bA, bI (either may be 0)
bA, bI = sp.symbols('bA bI', nonnegative=True)
R0 = (bA + al * bI / g) * X0 / r
xe = X0 / R0
ae = (X0 - xe) / T
ye = al * ae / g
S, a, y = sp.symbols('S a y')
R = 1 - S - a - y
F = lambda bA, bI: (mu - (bA * a + bI * y) * S - (mu + nu) * S + de * R, (bA * a + bI * y) * S - r * a,
                    al * a - g * y, ka * a + ga * y + nu * S - (de + mu) * R)
for i, f in enumerate(F(bA, bI)):
    check(f'equilibrium x*=X0/R0, a*=(X0-x*)/T, y*=al a*/g, equation {i + 1}', f.subs({S: xe, a: ae, y: ye}))
    check(f'  the same with bA = 0, equation {i + 1}', f.subs({S: xe, a: ae, y: ye}).subs(bA, 0))
check('sum of the four equations is 0', sum(F(bA, bI)))
check('tau = T/(R0-1)', xe / ae - T / (R0 - 1))
check('G g = alpha+kappa+gamma+mu-nu', G * g - (al + ka + ga + mu - nu))

# along the model, equilibrium value xs, as_ free; total population enters only through a*(r+de+de al/g) = A(X0-x*)
ys = al * as_ / g
B, tau = r * as_, xs / as_
sg, ep, vh, w = s - 1, e - 1, v - 1, v / e - 1
fS, fa, fy, _ = F((1 - q) * r / xs, q * r * as_ / (xs * ys))
sub = {S: xs * s, a: as_ * e, y: ys * v}
c0 = sp.solve(as_ * (r + de + de * al / g) - A * (sp.Symbol('X') - xs), sp.Symbol('X'))[0]  # X0 expressed by x*, a*
dS = fS.subs(sub) - (mu + de) + A * c0
da, dy = fa.subs(sub), fy.subs(sub)
dV0 = (1 - 1 / e) * da + q * B / (al * as_) * (1 - 1 / v) * dy
W = sg * ep * w - w ** 2 / (1 + w)
check("V0'/B = sigma eps + q W", dV0 / B - sg * ep - q * W)
U, Y, a_ = xs * sg + as_ * ep, ys * vh, as_ * ep
dU = dS + da
check("u' = -A u + (A-r-de) a - de y, free of q", dU - (-A * U + (A - r - de) * a_ - de * Y))
check("y' = al a - g y", dy - (al * a_ - g * Y))
N = -sg * w - w ** 2 / (1 + w)
check('(1) sigma eps + W = sigma v^ + N', sg * ep + W - sg * vh - N)
k = B / ((T + G) * A * xs * as_)
p = k * (r + de - A) / al
n = k / g * (A * (T * G + 1) * g ** 2 / al ** 2 - de * (r + de - A) / al)
Q = ((tau * sg + ep - vh) ** 2 + T * G * vh ** 2) / (tau * (T + G))
dS1 = (k * U + p * Y) * dU + (p * U + n * Y) * dy
check("(2) -S1' = B(sigma v^ + Q)", dS1 + B * (sg * vh + Q))
check("q = 1: V'/B = N - Q", (dV0.subs(q, 1) + dS1) / B - (N - Q))
check('eps - v^ = -e w', ep - vh + e * w)

# q = 0 form: Re H > 0
om = sp.Symbol('omega', positive=True)
num = sp.re(sp.expand((sp.I * om + r + de + de * al * (g - sp.I * om) / (g ** 2 + om ** 2)) * (A - sp.I * om)))
check('numerator of Re H', num - (A * (r + de) + om ** 2 + de * al * (A * g - om ** 2) / (g ** 2 + om ** 2)))
check('lower bound: A(r+de) - de al = (mu+nu) r + de(ka+mu) + A de', A * (r + de) - de * al - (mu + nu) * r - de * (ka + mu) - A * de)
# maximum of b w - w^2/(1+w) for 0 <= b < 1, with c = sqrt(1-b)
c, W1 = sp.symbols('c W1', positive=True)
check('(1-c)^2 - [b w - w^2/(1+w)] = (c(1+w)-1)^2/(1+w)', (1 - c) ** 2 - ((1 - c ** 2) * W1 - W1 ** 2 / (1 + W1)) - (c * (1 + W1) - 1) ** 2 / (1 + W1))
print('failures:', bad)
