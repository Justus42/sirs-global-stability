"""Reviewer check, exact (sympy): the algebra of sections 3 to 6 of SATZ.md. Written without using check.py."""
import sympy as sp
S,B,rho,b,t,tau,w,g,s = sp.symbols('S B rho b t tau omega gamma s', positive=True)
y,r,Z,ys,Zs,th = sp.symbols('y r Z y_s Z_s theta', positive=True)
L = sp.Symbol('L')  # <ln(S/rho)>
def zero(name, e): e = sp.simplify(sp.expand(e)); print(f"{name:58s}", "ok" if e == 0 else f"FAILS: {e}"); assert e == 0
# averages as free symbols; (a), (b), <Z>=theta<r>, y/(SB)=1/S-1/B are used, nothing else
mr, yB, yr, ZB = sp.symbols('mr yB yr ZB', positive=True)
R = L + rho/ys*(mr/rho - yB) + ys/b*yr - yB - ys/b + b/Zs*ZB - th*mr/Zs
rhs = R + ys/b*(1-yr) + b/ys*(yB - ZB/th)
zero("balance (6)", (L-rhs).subs(Zs, th*ys).subs(b, rho+ys))
R0 = L + rho/ys*(mr/rho - mr) + ys*yr - mr - ys     # theta = 0: B = b = 1, y = r
zero("balance (6), theta = 0", (L - R0 - ys*(1-yr)).subs(ys, 1-rho))
zero("y/(SB) = 1/S - 1/B", (B-S)/(S*B) - 1/S + 1/B)
zero("Cauchy term: product = y^2 rho/(b S B)", rho*r*y/(ys*S*B)*ys*y/(b*r) - y**2*rho/(b*S*B))
G = 2*sp.log(t/tau) + t**2 + tau**2 - 2 + 2*tau*(1/t-t)
zero("g(tau) = 0", G.subs(t, tau)); zero("g'(t)", sp.diff(G, t) - 2*(1+t**2)*(t-tau)/t**2)
zero("lower bound = g", (2*sp.log(t/tau) + 2*tau*(1/t-t) - (1-t**2) - (1-tau**2)) - G)
Ph = 1/(1+s) + 1/(1+s)/(g+s)                          # P = P(I>t) + P(I<=t<I+D)
zero("Re P(i w) for one rate", sp.re(sp.expand_complex(Ph.subs(s, sp.I*w))) - (1+1/g)/((1+w**2)*(1+w**2/g**2)))
# (d) for two rates without the Mao-Tian lemma: 1/Q^ = 1/theta + s/Q(0+) + k*s/(s+d), k, d > 0
p,q,a,c = sp.symbols('p q a c', positive=True); Qh = p/(s+a)+q/(s+c); d = (p*c+q*a)/(p+q)
k = sp.factor(sp.limit(-(s+d)/Qh, s, -d)/d)
zero("1/Q^ for two rates", 1/Qh - 1/(p/a+q/c) - s/(p+q) - k*s/(s+d)); print("   k =", k, "(>= 0, zero only for equal rates)")
