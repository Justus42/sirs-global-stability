"""Symbolic check of the identities in BEWEIS.md, sections 1 and 2. Every line must be 0; the last three lines
are controls with a deliberately wrong rate or term and must say True (not 0)."""
from sympy import *
K,m,c=symbols('K m c',positive=True)
mu=1/K; ka=K-1/K; nu=K**4; eta=m*K**2; de=(K-1)*(K**4+K**2-1)-m*K**2-1/K
S=1/(1+m*K); xs=S*(K-1)/K**2; bs=S*(1-1/K); zs=S/K**2; F=K**2; r=ka+mu; e=de+mu+eta
def Z(t, name=''): print(name, simplify(t))
# equilibrium
Z(mu-(mu+nu)*xs+de*zs-xs*F, "equilibrium x")
Z(xs*F-r*bs, "equilibrium b")
Z(ka*bs+nu*xs-e*zs, "equilibrium z")
# the same for all equations of the full model, from the rates: a, y separately, W, and the cities C
WMC=K**3*(1+c*K)/c; WCM=c*K*(1+m*K)/(K-1)                 # W(M_j, C_{j-1}), W(C_j, M_j)
xC=1/(1+c*K); bC=c*xC/K; zC=ka*bC/mu
aM,yM,aC,yC=K*bs/(K+1),bs/(K+1),K*bC/(K+1),bC/(K+1)
FM,FC=WMC*(aC+yC),WCM*(aM+yM)
for name,x_,a_,y_,z_,F_,nu_,de_,eta_ in (("M",xs,aM,yM,zs,FM,nu,de,eta),("C",xC,aC,yC,zC,FC,0,0,0)):
    Z(mu*(1-x_)+de_*z_-nu_*x_-x_*F_, f"full equilibrium {name}, x")
    Z(x_*F_-(1+ka+mu)*a_, f"full equilibrium {name}, a")
    Z(a_-(ka+mu)*y_, f"full equilibrium {name}, y")
    Z(ka*(a_+y_)+nu_*x_-(de_+mu+eta_)*z_, f"full equilibrium {name}, z")
Z(FM-F, "force on M"); Z(FC-c, "force on C")
v,P,Y,G,Zz,vm,Pm,Gm=symbols('v P Y G Z vm Pm Gm')
phi=Pm*vm+Gm/K; q=(v+Y/K)/phi; u=q+Zz/K; p=q-Zz/(K*(K-1))
n=(1-1/K)*v+q/K
dx=(mu-(mu+nu)*xs*p+de*zs*u-xs*p*F*phi)/xs
dv=(xs*p*F*phi-r*bs*v)/bs
du=(ka*bs*v+nu*xs*p-e*zs*u)/zs
W=Y-phi*Zz/(K-1)
Z(dv-W, "v'")
Z((xs*dx+bs*dv+zs*du)/S-(m*(1-u)+(1-n)/K), "size'")
# C city
xc=1/(1+c*K); Fc=c
f=c*(1-P*v)+(1-P)/K
Z((mu-mu*xc*P-xc*P*Fc*v)/xc-f, "P'")
V=P*v+G/K
# V' from the rates: b' = x W b_M - (kappa + mu) b, divided by the equilibrium value
dV=(xC*P*WCM*bs*v-r*bC*V)/bC
Z(dV-K*(P*v-V), "V'")
# G' = K(V'-(Pv)')
Z(K*(dV-f*v-P*W) - K*(-G-v*f-P*W), "G'")
# phi' = -G_
dq=(xs*dx+zs*du)/(xs+zs)
Z(dq-K*(m*(1-u)+(1-n)/K-(1-1/K)*W), "q'")
bY=K*phi*(m*(1-u)+(1-n)/K-(1-1/K)*W)-W-Gm*q
Z(K*(-Gm*q+phi*dq-dv)-K*bY, "Y'")
bZ=-(K**4+K**2-1)*Zz+(K**2-1)*(K-1)*(v-p)-K*(m*(1-u)+(1-n)/K-(1-1/K)*W)
Z(K*(du-dq)-K*bZ, "Z'")
# R0^2 is the product around one pair
R=lambda k: (mu*e/(mu*e+nu*(mu+eta))/xs*(1+c*K)).subs({m:Rational(399,2000),c:Rational(2847,10**6),K:k})
print("R0 at K = 10^32:", N(sqrt(R(10**32)),6), " R0^2 > 1 exactly:", R(10**32)>1)
print("rates of the cities M at K = 10^32:", [N(t.subs({m:Rational(399,2000),K:10**32}),4) for t in (nu,eta,de)])
print("control, wrong nu:", simplify(mu-(mu+2*nu)*xs+de*zs-xs*F)!=0)
print("control, W(C, M) with factor 2:", simplify(mu*(1-xC)-2*xC*FC)!=0)
print("control, Y' without G_ q:", simplify(K*(-Gm*q+phi*dq-dv)-K*(bY+Gm*q))!=0)
