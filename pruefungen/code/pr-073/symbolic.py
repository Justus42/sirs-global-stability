"""Exact (sympy) check of every formula in section 3 of verallgemeinerung/vermutung-15/SATZ.md, PR 73.

Written by the reviewer from the model equations, without using the author's scripts.
"""
import sympy as sp

mu, nu, de, al, ka, ga, bA, bI = sp.symbols('mu nu delta alpha kappa gamma beta_A beta_I', positive=True)
S, Y, I = sp.symbols('S a y', positive=True)          # susceptible, first stage, second stage
A, r, g = mu + nu + de, al + ka + mu, ga + mu
R = 1 - S - Y - I
J = S * (bA * Y + bI * I)
dS = mu - J - (mu + nu) * S + de * R
dY = J - (al + ka + mu) * Y
dI = al * Y - (ga + mu) * I
dR = ka * Y + ga * I + nu * S - (de + mu) * R


def zero(name, expr):
    e = sp.simplify(sp.together(expr))
    assert e == 0, (name, e)
    print('ok  ', name)


zero('population is constant', dS + dY + dI + dR)
zero('reduced x equation', dS - ((mu + de) - A * S - de * (Y + I) - J))

# equilibrium, share q, R0 > 1 equivalent to positivity
xs = r * g / (g * bA + al * bI)
as_ = (mu + de - A * xs) / (de * (1 + al / g) + r)
ys = al * as_ / g
eq = {S: xs, Y: as_, I: ys}
for n, f in (('S', dS), ('A', dY), ('I', dI)):
    zero(f'equilibrium equation {n}', f.subs(eq, simultaneous=True))
q = al * bI / (g * bA + al * bI)
zero('q is the share of the second stage', q - bI * ys / (bA * as_ + bI * ys))
R0 = (bA + al * bI / g) * (de + mu) / (r * A)          # formula (5) of arXiv 2109.05122
zero('a* > 0 iff R0 > 1', as_ - A * xs * (R0 - 1) / (de * (1 + al / g) + r))

# step 1
s, e, v, qq = sp.symbols('s e v q', positive=True)
sig, eps, rho = s - 1, e - 1, v / e
dV0 = (1 - 1 / e) * (s * ((1 - qq) * e + qq * v) - e) + qq * (1 - 1 / v) * (e - v)
W = sig * eps * (rho - 1) - (rho - 1) ** 2 / rho
zero("step 1: V0'/B = sigma eps + q W", dV0 - sig * eps - qq * W)
B = r * as_
zero("step 1: a' in scaled variables", (dY - B * (s * ((1 - q) * e + q * v) - e)).subs({S: xs * s, Y: as_ * e, I: ys * v}, simultaneous=True))
zero("step 1: y' in scaled variables", (dI - al * as_ * (e - v)).subs({Y: as_ * e, I: ys * v}, simultaneous=True))

# step 2, last case: maximum of p d - d^2/(1+d), with p = 1 - w^2, 0 < w < 1, c = 1 + d
w, c = sp.symbols('w c', positive=True)
f = (1 - w ** 2) * (c - 1) - (c - 1) ** 2 / c
zero('step 2: (1-w)^2 - f = (w c - 1)^2 / c', (1 - w) ** 2 - f - (w * c - 1) ** 2 / c)
zero('step 2: p - (1-w)^2 = 2 w (1-w)', (1 - w ** 2) - (1 - w) ** 2 - 2 * w * (1 - w))

# step 3: linear equations and transfer function
u_ = (S + Y) - (xs + as_)
zero("step 3: (x+a)' ", (dS + dY) - (-A * u_ + (A - r - de) * (Y - as_) - de * (I - ys)))
lam = sp.symbols('lambda')
H = (lam + r + de + de * al / (lam + g)) / (lam + A)
yh = al / (lam + g)
uh = ((A - r - de) - de * yh) / (lam + A)
zero('step 3: transfer function to x is -H', uh - 1 + H)
zero('step 3: transfer function to y/y*', yh / ys - g / (lam + g) / as_)

# corollary: real part of H on the imaginary axis
om = sp.symbols('omega', real=True)
num = sp.expand_complex((sp.I * om + r + de + de * al * (g - sp.I * om) / (g ** 2 + om ** 2)) * (A - sp.I * om))
zero('corollary: numerator of Re H', sp.re(num) - (A * (r + de) + om ** 2 + de * al * (A * g - om ** 2) / (g ** 2 + om ** 2)))
zero('corollary: A(r+delta) - delta alpha - A delta = A r - delta alpha >= 0',
     A * r - de * al - ((mu + nu) * r + de * (ka + mu)))
