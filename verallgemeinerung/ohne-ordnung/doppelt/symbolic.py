"""Exact checks of the identities in ../DOPPELT.md. Every line must print True, the control line must print False."""
import sympy as sp
S = sp.symbols
def zero(e, sub={}): return sp.simplify(sp.expand_log(sp.expand(sp.simplify(e.subs(sub))), force=True)) == 0
h = lambda v: v - 1 - sp.log(v)

# --- one city: coordinates and E ---
g_, de, nu, q1, q2, tau, X, T, k, p, u, w, F, eps = S('gamma delta nu q1 q2 tau X T k p u omega F epsilon', positive=True)
# parametrise by q1, q2, tau:  r = q1 + gamma tau,  e = q1 + delta/tau,  q2 = e + gamma tau
r = q1 + g_*tau; e = q1 + de/tau; q2_ = q1 + de/tau + g_*tau
a = k*q1 + tau*nu; muS = a - nu; sig = (k - 1)*q1
print('q1 q2 = re - gamma delta      ', zero(q1*q2_ - r*e + g_*de))
print('(q2-q1)^2 >= 4 gamma delta    ', zero((q2_ - q1)**2 - 4*g_*de - (de/tau - g_*tau)**2))
Z = g_*T/q2_                                      # definition of T: q2 z* = gamma T
Y_ = (e*Z - nu*X)/g_                              # equilibrium, z-equation
D = de*Z; Js = r*Y_
P0 = X + Y_ + tau*Z; gx = X/T; g = (1 - nu/g_)*gx; Y = 1 + g; kap = (k - 1)*gx; y0 = Y - gx
print('P*/T = 1 + g                  ', zero(P0/T - Y), '| y0 = 1 - nu/gamma g_x', zero(y0 - 1 + nu/g_*gx))
eqx = sp.solve(sp.Eq(muS - a*X + D, Js), T)       # equilibrium, x-equation fixes T
muS_eq = q1*P0 + sig*X
theta = q1*q2_/(g_*de)
print('muS = q1 P* + sigma X  <=>  x-equation', zero((muS_eq - a*X + D - Js)))
A = muS_eq                                        # recruitment written with this value; a X etc. stay exact
print('muS/D = theta (Y + kappa)     ', zero(A/D - theta*(Y + kap)))
print('aX/D - (g_x-g) - k theta g_x = nu r tau X/(gamma delta T)', zero(a*X/D - (gx - g) - k*theta*gx - nu*r*tau*X/(g_*de*T)))
x = p*X; z = u*Z; P = P0 + T*w; y = P - x - tau*z
xd = A - a*x + de*z - x*F; yd = x*F - r*y; zd = g_*y + nu*x - e*z
Pd = xd + yd + tau*zd; m = 1 + w + g - g*p; Q = w + kap*(p - 1); M = 1 + w
print("omega' = -q1 Q                ", zero(Pd/T + q1*Q)); print("u' = -q2 (u - m)               ", zero(zd/Z + q2_*(u - m)))
# E = J* ln p + J(1/p - 1) - G(x)' - storage'   with J = x F
E_xy = Js*sp.log(p) + x*F*(1/p - 1) - (1 - 1/p)*xd
print('E without storage             ', zero(E_xy/D - ((1 + A/D)*h(1/p) + a*X/D*h(p) - (u - 1)*(1 - 1/p))))

# --- E in reduced variables; case g >= 0, then g <= 0 ---
G, gX, c, th, lam = S('g g_x c theta lambda', positive=True); s_ = S('s', positive=True)
def E(G, gX, neg):
    Y = 1 + G; ka = (k - 1)*gX; y0 = Y - gX; aa = k*gX/(y0 + k*gX); M = 1 + w; m = M + G - G*p; Q = w + ka*(p - 1)
    Psi = M*h(u/M) if neg else M**2/(M + G)*h(u/M)
    return (1 + th*(Y + ka))*h(1/p) + (gX - G + th*k*gX)*h(p) - (u - 1)*(1 - 1/p) + aa*w/ka*Q + sp.diff(Psi, u)*(u - m) + eps*sp.diff(Psi, w)*Q
qq, L = S('q Lambda', positive=True)
M = 1 + w; ka = (k - 1)*gX; y0 = 1 + G - gX; b = y0 + k*gX; aa = k*gX/b; N = M + G; xi = G/N; K = M/N; Qr = w + ka*(qq**2 - 1); mr = N - G*qq**2
FF = 2*h(1/qq) + 2*w*(1/qq - 1) + M*xi*(qq - 1)**2 + (gX - G)*h(qq**2) + aa*w*(qq**2 - 1) + k*w**2/((k - 1)*b)
B0 = xi*(qq - 1) - (1 + xi)*sp.log(qq); cc = 1 + xi - xi*qq
full = FF + th*((1 + G + ka)*h(1/qq**2) + k*gX*h(qq**2)) + K*(mr/qq*(sp.exp(L) + sp.exp(-L) - 2) + eps*Qr*(B0 + xi*qq*(sp.exp(L) - 1 - L) - cc*L))
Eq = E(G, gX, False).subs({u: M*qq*sp.exp(L)}).subs(p, qq**2)
print('formula (7), g >= 0           ', zero(Eq - full))
bad = full.subs(th, th) + w/100; print('control (must be False)       ', zero(Eq - bad))
# reduction for g = -s <= 0:  E = s (e^{L-t} + e^{t-L} - 2) + Y E^(g=0) with everything divided by Y = 1 - s
t = S('t', real=True); Yy = 1 - s_
lhs = E(-s_, gX, True).subs(u, M*sp.exp(L)).subs(p, sp.exp(t))
hat = E(sp.Integer(0), gX, True).subs(u, M*sp.exp(L)).subs(p, sp.exp(t)).subs({gX: gX/Yy, w: w/Yy}, simultaneous=True)
print('reduction, g <= 0             ', zero(lhs - s_*(sp.exp(L - t) + sp.exp(t - L) - 2) - Yy*hat))
v, rho = S('v rho', positive=True)
print('(8): 1-q^2+(1-q)^2 = 2(1-q)   ', zero(2*h(v) - 2*rho*(v - 1) + rho*(1 - 1/v**2) + rho*(1 - 1/v)**2 - (2*h(v) - 2*rho*(v - 1)**2/v)))
