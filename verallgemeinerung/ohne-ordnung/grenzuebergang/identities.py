"""Symbolic check of the identities in BEWEIS.md, sections 1 and 2 (every line must print only zeros)."""
import sympy as sp
K, m, c, p, v, u, P, V, U, phi, g_ = sp.symbols('K m c p v u P V U phi g_')
F = K**2 / (2*m)
s = sp.simplify
# time derivatives, divided by tau; phi is V of the preceding pair, so phi' = -K g_
dp = K*(1 - p) - F*(p*phi - 1) + (F - 1)*(u - 1); dv = K*(p*phi - v); du = K*(v - u)
dP = (1 - P)/K - (c + 1/K)*(P*v - 1) + (U - 1)/K; dV = K*(P*v - V); dU = K*(V - U); dphi = -K*g_
y, w, g, k = p*phi - u, v - u, V - P*v, U - V
print('y w  ', s(dp*phi + p*dphi - du - (-F*phi*y + K*(phi - y - u) + phi*(1 - u) - K*p*g_ - K*w)), s(dv - du - (-2*K*w + K*y)))
print('g k  ', s(dV - dP*v - P*dv - (-K*g - v*dP - P*K*(y - w))), s(dU - dV - (-K*k + K*g)))
print('P    ', s(dP - (c*(1 - P*v) + (1 - P - P*v + U)/K)))
zeta = m/K*p + v/2 + (sp.Rational(1, 2) - m/K**2)*u
dz = m/K*dp + dv/2 + (sp.Rational(1, 2) - m/K**2)*du
print('zeta ', s(dz - (m*(1 - p) + m/K*(1 - v))), s(zeta - u - (m/K*p + w/2 - m/K**2*u)), s(zeta - v - (m/K*p - w/2 - m/K**2*u)))
# the rates reproduce the normalised model: A = muS, r = gamma + muI, e = delta + muR, B = delta*gamma*F/(r*e)
for name, A, B, FF, gam, dlt, muI, muR, x in (
        ('M', K, F - 1, F, K - m/K, K*(K**2 - 2*m)/(K**2 - m), m/K, K*m/(K**2 - m), K/(K + 1)),
        ('C', 1/K, 1/K, c + 1/K, K/2, 2*K/(c*K + 1), K/2, K*(c*K - 1)/(c*K + 1), 1/(1 + c*K))):
    print(name, '   ', s(gam + muI - K), s(dlt + muR - K), s(dlt*gam*FF/K**2 - B), s(x - A/(A + FF - B)))
