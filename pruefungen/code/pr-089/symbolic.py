# Own derivation starting from the model equations (sympy exact), plus (D) figures.
import sympy as sp
a,r,d,dl,s,x,y,z,xs,Fr,Fs,f,fs=sp.symbols('a r d delta rho x y z xs F Fstar f fstar',positive=True)
the=sp.Symbol('theta_eta',real=True)
g=(r-s)*(d-s)/dl
Js=fs*Fs; ys=Js/r; zs=g*ys/d
# equilibrium relation for a
asol=sp.solve(a*(1-xs)+dl*zs-Js,Fs)[0]   # F* from xs
sub=lambda e: sp.simplify(e.subs(Fs,asol))
J=f*Fr
dx,dy,dz=a*(1-x)+dl*z-J, J-r*y, g*y-d*z
lam=dl/(d-s); K=(d-s)/(r+d-s); b=a*r*d/(s*(r+d-s)); kap=K*r*(s-a)/s**2
m=x+y+lam*z; ms=xs+ys+lam*zs
print('m eq', sub(a*(1-xs)-s*(ms-xs))==0, sp.simplify(dx+dy+lam*dz-(a*(1-x)-s*(m-x)))==0)
eta=xs+s*(m-ms)/(s-a); deta=s/(s-a)*(dx+dy+lam*dz)
print("eta'", sub(deta-s*(x-eta))==0)
# V' = (3) with logs separated: h(q)=q-1-L
Lphi,Lv,Lpi,Lw=sp.symbols('Lphi Lv Lpi Lw')
phi=Fr/Fs; v=y/ys; w=fs/f; th=1-w; pi=1-K*v*th
h=lambda q,L:q-1-L
Vd=(1-K)*th*dx+(1-1/v)*dy+kap*the*deta
R=Js*(h(phi,Lphi)-h(v,Lv))-Js*h(phi*pi/(v*w),Lphi+Lpi-Lv-Lw)-Js*(h(w,Lw)-h(pi,Lpi))-b*th*(x-xs)-kap*s*(th-the)*(x-eta)
print('(3)', sub(Vd-R)==0)
print('b(1-xs)=r ys', sub(b*(1-xs)-r*ys)==0, 'K(1-xs)/ys', sub(K*(1-xs)/ys-s*(d-s)/(a*d))==0)
# a=0 closed: gamma=r, d=delta, rho=0, K=d/(r+d), b=rd/(r+d), x+y+z=1
K0=d/(r+d); b0=r*d/(r+d); z0=1-x-y; J0=r*d*(1-xs)/(r+d)
ph=sp.Symbol('phi',positive=True); W=sp.Symbol('w',positive=True); T=1-W; v0=y*r/J0; p0=1-K0*v0*T
dx0=d*z0-J0*ph/W; dy0=J0*ph/W-r*y
V0=(1-K0)*T*dx0+(1-1/v0)*dy0
R0=J0*(h(ph,Lphi)-h(v0,Lv))-J0*h(ph*p0/(v0*W),Lphi+Lpi-Lv-Lw)-J0*(h(W,Lw)-h(p0,Lpi))-b0*T*(x-xs)
print('(3) a=0', sp.simplify(V0-R0)==0, sp.simplify(b0*(1-xs)-J0)==0, sp.simplify(K0*(1-xs)-J0/r)==0)
# delta=0
JJ=a*(1-xs); v1=y*r/JJ
V1=T*(a*(1-x)-JJ*ph/W)+(1-1/v1)*(JJ*ph/W-r*y)
R1=JJ*(h(ph,Lphi)-h(v1,Lv))-JJ*h(ph/(v1*W),Lphi-Lv-Lw)-JJ*h(W,Lw)-a*T*(x-xs)
print('(3) delta=0', sp.simplify(V1-R1)==0)
# finding 1: f(x) = x, x* = 1/2, smallest x of the solution 3/5, theta constant below 3/5: P(0) is negative
print('P(0) with theta frozen below 3/5:', -sp.Rational(1,2)*(1-sp.Rational(1,2)/sp.Rational(3,5)))
# extra death rate allowed by (D): 80 years of life, one week ill, immunity 1 and 10 years
from mpmath import mp,mpf,sqrt,findroot
def share(imm):
    A=mpf(1)/80; G=mpf(365.25)/7; D=mpf(1)/imm
    def F(p):
        R=A+p+G; Q=A+D; S=((R+Q)-sqrt((R-Q)**2+4*G*D))/2
        return S*(Q-S)-A*Q
    lo,hi=mpf(0),mpf(50)
    for _ in range(200):
        q=(lo+hi)/2
        if F(q)<=0: lo=q
        else: hi=q
    return 100*lo/(A+lo+G), F(mpf(0)), F(mpf(50))
print('share of infected dying, percent:', float(share(1)[0]), float(share(10)[0]))
