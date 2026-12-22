# Formula (3) for equal death rates (rho = a) and total 1.
import sympy as sp
a,g,dl,xs,x,y,ph,W=sp.symbols('a gamma delta xs x y phi w',positive=True)
Lphi,Lv,Lpi,Lw=sp.symbols('Lphi Lv Lpi Lw'); h=lambda q,L:q-1-L
r=a+g; d=a+dl; z=1-x-y
J=a*(1-xs)/(1-g*dl/(r*d)); K=dl/(r+dl); b=r*d/(r+dl); v=y*r/J; T=1-W; p=1-K*v*T
V=(1-K)*T*(a*(1-x)+dl*z-J*ph/W)+(1-1/v)*(J*ph/W-r*y)
R=J*(h(ph,Lphi)-h(v,Lv))-J*h(ph*p/(v*W),Lphi+Lpi-Lv-Lw)-J*(h(W,Lw)-h(p,Lpi))-b*T*(x-xs)
print('(3) equal death rates, total 1:', sp.simplify(V-R)==0)
