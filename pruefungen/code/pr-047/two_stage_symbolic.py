"""Two stages: every identity used in the hand proof, re-derived from the differential equations (sympy)."""
import sympy as sp

s, v, u1, u, X, Y, Z1, phi = sp.symbols("s v u1 u X Y Z1 phi", positive=True)
Z2 = 1 - X - Y - Z1
M, N = Z1 + Z2, 1 - X
g = sp.Symbol("gamma", positive=True)
f = g * Y / X                                                   # f* from x* f* = gamma y*
d1, d2 = g * Y / Z1, g * Y / Z2
x, y, z1, z2 = s * X, v * Y, u1 * Z1, u * Z2
dx, dy = d2 * z2 - x * f * phi, x * f * phi - g * y
dz1, dz2 = g * y - d1 * z1, d1 * z1 - d2 * z2
Vdot = (M / (Y + M) * (1 - X / x) * dx + (1 - Y / y) * dy + Y * Z1 / M * (1 - Z1 / z1) * dz1
        + Z1 * (1 - Z2 / z2) * dz2) / (g * Y)
theta, lam = Y / N, M / N
c = 1 + (s - 1) * (1 - theta * v)
diss = Z1 * (1 - 1 / u) * (u - u1) + Y * Z1 / M * (1 - 1 / u1) * (u1 - v)
claim = phi - v + 1 - phi / v * c + lam * (1 - 1 / s) * u - diss
zero = lambda e: sp.simplify(sp.together(sp.expand(e))) == 0
print("U' formula:", zero(Vdot - claim))

t, p, w, l, ze, NN, q = sp.symbols("t p y lambda zeta N q")      # w is the y of section 3.2
F_rest = ze * NN * l * (1 - l / w) * (w - p) / l + (1 - l) * NN * ze * (1 - l / p) * (p / l - t / (1 - l))
E = ze * (w - 1 - t - 2 * p + p / l + l * (p / w + t / p))
print("E formula:", zero(F_rest - NN * E))
A = t + ze * p + (1 - ze) * w
D = 1 - (1 - q) * A
ss = 1 / (1 - q)
sol = sp.solve((1 - NN) * ss + NN * A - 1, NN)
sol = [r for r in sol if r != 0]
print("q = N D from the sum of shares:", zero(q - sol[0] * D))
print("D - q = (1-q)(1-A):", zero(D - q - (1 - q) * (1 - A)))
print("c = (1-qt)/(1-q):", zero(1 + (ss - 1) * (1 - t) - (1 - q * t) / (1 - q)))

k, S = 1 - t, t + w
sig = S - 1
W2 = t + k**2 / w
R = sp.Symbol("w", positive=True)
Psi = sig * (-2 + 2 * k / (w * R)) + sig - 2 + 2 * R
print("Psi(k) = -sigma-2+2/w:", zero(sp.expand((Psi - (-sig - 2 + 2 / R)) * R).subs(R**2, W2)))
print("w^2 - 1/(1+sigma):", zero(W2 - 1 / S - sig**2 * t / (S * w)))
qmax = p                                                         # name reuse: q at the maximum of R(q)
z = (1 - q) / (1 - q * t)
n = 1 - t * z
y0 = k / ((1 - q) * (1 - q * t))
print("maximiser: k^2/y = k^3 z/n^2, y(1-q) = n:", zero(k**2 / y0 - k**3 * z / n**2), zero(y0 * (1 - q) - n))
print("R'(q):", zero(sp.diff(q * w + sp.log(1 - q) - sp.log(1 - q * t), q) - (w - k / ((1 - q) * (1 - q * t)))))
m = sp.Symbol("n")
print("cubic:", zero((m + t) * (t**2 * m**2 + k**3 * (1 - m)) - (1 - m) * m**2 - (m - k)**2 * ((1 + t**2) * m + k * t)))
r = sp.Symbol("r", positive=True)
psi = t + p
B = w - 1 - t - 2 * p + 2 * r
eps = sp.Symbol("epsilon")
print("(*):", zero(B + (1 - (1 - q) * psi) * (eps - sig) - (psi * (sig - 2) + 2 * r + (1 - psi) * eps + q * psi * (eps - sig))))
print("step 4:", zero(t + p**2 / w - psi**2 / S - t * w / S * (1 - p / w)**2))
print("t >= 1, psi <= 2:", zero(B + (psi - 1) * sig - (psi * (sig - 2) + 2 * r)))
print("t >= 1, psi > 2:", zero(B + (psi - 1) * w + t - 1 - (psi * w - 2 * p - 2 + 2 * r)))
a, b, cc, d = sp.symbols("a b c d")
a1, a2, a3, a4 = a + cc, b + d + a * cc, a * d + b * cc, b * d
print("quartic, H:", zero(a1 * a2 * a3 - a3**2 - a1**2 * a4 - a * cc * ((b - d)**2 + (a + cc) * (a * d + b * cc))))
