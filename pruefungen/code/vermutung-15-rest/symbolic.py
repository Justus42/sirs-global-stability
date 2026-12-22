"""Exact checks (sympy) for the review of verallgemeinerung/vermutung-15-rest/SATZ.md, written without its programs.

V' is taken from all four original equations, not from the reduced system.
"""
import sympy as sp

al, ka, ga, de, mu, nu, X, q, s, e, v = sp.symbols('alpha kappa gamma delta mu nu X q s e v', positive=True)
A, r, g = mu + nu + de, al + ka + mu, ga + mu


def ok(name, expr):
    print(f'{name}: {sp.cancel(sp.together(expr)) == 0}')


# endemic equilibrium with x* = X and share q of the second stage; mu is kept as birth and death rate
T = (al + ka + mu + de + de * al / g) / A
G = 1 + (al + ka - nu) / g
X0 = (mu + de) / A
a = (X0 - X) / T
y = al * a / g
bA, bI = (1 - q) * r / X, q * r * g / (al * X)


def field(S, I1, I2):
    R = 1 - S - I1 - I2
    J = (bA * I1 + bI * I2) * S
    return (mu - J - (mu + nu) * S + de * R, J - (al + ka + mu) * I1, al * I1 - (ga + mu) * I2,
            ka * I1 + ga * I2 + nu * S - (de + mu) * R)


for name, f in zip('SAIR', field(X, a, y)):
    ok(f"equilibrium, {name}' = 0", f)
ok('S + A + I + R stays 1', sum(field(X * s, a * e, y * v)))
R0 = X0 * (bA + al * bI / g) / r
ok('R0 = X0/x*', R0 - X0 / X)
ok('q = beta_I y*/(beta_A a* + beta_I y*)', bI * y / (bA * a + bI * y) - q)
ok('(5) x*/a* = T/(R0-1)', X / a - T / (R0 - 1))
ok('(3) A g (G-T)', A * g * (G - T) - de * (ka - nu) + (ga - nu) * (al + ka - nu))
ok("x' = A (X0 - x) - delta (a+y) - J",
   field(X * s, a * e, y * v)[0] - A * (X0 - X * s) + de * (a * e + y * v) + X * s * (bA * a * e + bI * y * v))
dS, dA, dI, _ = field(X * s, a * e, y * v)
x, a1, y1 = X * s, a * e, y * v
Lrate = X0 * bI / g
ok("step 0: L' = r(R0-1)a + (x-X0)(beta_A a + beta_I y)",
   dA + Lrate * dI - r * (R0 - 1) * a1 - (x - X0) * (bA * a1 + bI * y1))

# V0' and S' separately
B = r * a
sg, ep, vh = s - 1, e - 1, v - 1
w = v / e - 1
W = sg * ep * w - w ** 2 / (1 + w)
dV0 = (1 - 1 / e) * dA + q * B / (al * a) * (1 - 1 / v) * dI
ok("V0'/B = sigma eps + q W", dV0 / B - sg * ep - q * W)
ok('v^ = eps + (1+eps) w', vh - ep - (1 + ep) * w)
h = (T + G) / 2 - 1
M = (T * G + 1) / 2 - h
k = B / (2 * A * X * a)
p = k * (r + de - A) / al
n = k / g * (2 * A * M * g ** 2 / al ** 2 - de * (r + de - A) / al)
u, yy = X * sg + a * ep, y * vh
dSq = (k * u + p * yy) * (dS + dA) + (p * u + n * yy) * dI
tau = X / a
R = tau * sg ** 2 / 2 + ep ** 2 / (2 * tau) + h * sg * vh + M * vh ** 2 / tau - (1 - h) * ep * vh / tau
ok("(4) S' = -B (sigma eps + R)", dSq + B * (sg * ep + R))
ok("V'/B = -(1-q) R - q (R - W)", (dV0 + dSq) / B + (1 - q) * R + q * (R - W))

# steps 2 and 3, T and G now free
T, G, x_, y_, z, t, f, c, b, d, eta, ps = sp.symbols('T G x_ y_ z t f c b d eta psi', real=True)
h = (T + G) / 2 - 1
M = (T * G + 1) / 2 - h
De = T * G - 2 * h ** 2
R = x_ ** 2 / 2 + y_ ** 2 / 2 + h * x_ * z + M * z ** 2 - (1 - h) * y_ * z
ok('circle: 2 Delta = 4 - (T-2)^2 - (G-2)^2', 2 * De - 4 + (T - 2) ** 2 + (G - 2) ** 2)
ok('(6)', 2 * M - De - h ** 2 - (1 - h) ** 2)
ok('R as sum of squares', R - (x_ + h * z) ** 2 / 2 - (y_ - (1 - h) * z) ** 2 / 2 - De * z ** 2 / 2)
ok('case 1', R - x_ * (z - y_) - (x_ + y_) ** 2 / 2 + (1 - h) * (x_ + y_) * z - M * z ** 2)
ok('case 2 (X = -t)', R.subs(x_, -t) - t * (y_ - z) - (t - y_) ** 2 / 2 - (1 - h) * (t - y_) * z - M * z ** 2)
ww, ee = sp.symbols('w e_')
vh_ = (ee - 1) + ee * ww
ok('case 2, W', -b * (ee - 1) * ww - ww ** 2 / (1 + ww)
   - (ee - 1 - vh_) / (ee * (1 + vh_)) * (b * (ee - 1) * (1 + vh_) - (ee - 1 - vh_)))
ok('case 3, W', d * ww - ww ** 2 / (1 + ww) - (d - (1 - d) * ww) * ww / (1 + ww))
Q = d ** 2 + 2 * M * z ** 2 - 2 * (1 - h) * d * z
ok('case 3, Q', Q - (d - (1 - h) * z) ** 2 - (De + h ** 2) * z ** 2)
F = c ** 2 / 2 - (1 - h) * c + M
K = f ** 2 / 2 - h * f + F - c * f
ok('case 4, F(1) = TG/2', F.subs(c, 1) - T * G / 2)
ok('case 4, K(f,1)', K.subs(c, 1) - (f - T) * (f - G) / 2)
ok('case 4, interior minimum', K.subs(c, 1 - h + f) - (T * G - h ** 2) / 2 + f)
ok('case 4, value at f = h', T * G + 1 - (1 + h) ** 2 - 1 + (G - T) ** 2 / 4)
ok('case 4, psi in z', ((z - c * z) / (1 - c * z)).subs(z, T / f) - T * (1 - c) / (f - c * T))
