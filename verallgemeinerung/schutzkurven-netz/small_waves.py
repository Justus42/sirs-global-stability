"""Fourth-order coefficient of the gap for small waves, when the first harmonic sits exactly on the criterion.
a = ln v = e cos t + e^2 (c cos 2t + d sin 2t); kappa(1+Phat(i w)) = -i w ; kappa(1+Phat(2 i w)) = A + i B, A >= 0."""
import sympy as sp
t,e,w,A,B,c,d=sp.symbols('t e omega A B c d',real=True)
av=lambda f: sp.integrate(sp.expand(sp.expand(f).rewrite(sp.cos)),(t,0,2*sp.pi))/(2*sp.pi)
def trunc(f,n=4):
    f=sp.expand(f); return sum(f.coeff(e,k)*e**k for k in range(n+1))
def mean(f):
    f=trunc(f); return sum(sp.simplify(sp.integrate(sp.expand(sp.fu(f.coeff(e,k)) if False else f.coeff(e,k)),(t,0,2*sp.pi))/(2*sp.pi))*e**k for k in range(5))
a=e*sp.cos(t)+e**2*(c*sp.cos(2*t)+d*sp.sin(2*t))
v=trunc(sum(a**k/sp.factorial(k) for k in range(5)))
def four(f,n,fn): return sp.integrate(sp.expand(f*fn(n*t)),(t,0,2*sp.pi))/sp.pi
# sigma = -(kappa(1+P)) w, harmonics 1 and 2 (harmonic 3 enters only at order 6 or with order-3 terms times order-1: orthogonal; checked by keeping symbols)
A3,B3=sp.symbols('A3 B3',real=True)
sig=0
for n,(Re,Im) in {1:(0,-w),2:(A,B),3:(A3,B3)}.items():
    C=trunc(four(v,n,sp.cos)); S=trunc(four(v,n,sp.sin))
    # w_n = Re[(C - iS) e^{int}],  multiplied by (Re+i Im)
    Cn=Re*C+Im*S; Sn=Re*S-Im*C
    sig-=Cn*sp.cos(n*t)+Sn*sp.sin(n*t)
sig=trunc(sig)   # mean value of s is scaled to 1 (allowed: gap does not change under scaling of s)
rho=w*sp.diff(a,t)
ln=lambda x: trunc(x-x**2/2+x**3/3-x**4/4)
inv=trunc(1-sig+sig**2-sig**3+sig**4)
phi=trunc(v*trunc((1+rho)*inv))
lnmean=lambda f: ln(sp.expand(mean(f)-1))
J=trunc(lnmean(phi)-lnmean(v)-mean(ln(rho))+mean(ln(sig)))
print('orders 2,3:',sp.simplify(J.coeff(e,2)),sp.simplify(J.coeff(e,3)))
J4=sp.expand(sp.simplify(J.coeff(e,4))); print('J4 =',sp.collect(J4,[c,d]))
H=sp.hessian(J4,(c,d)); print('Hessian',sp.simplify(H),'det',sp.factor(H.det()))
sol=sp.solve([sp.diff(J4,c),sp.diff(J4,d)],[c,d],dict=True)
if sol:
    m=sp.factor(sp.simplify(J4.subs(sol[0]))); print('min over c,d:',m); print('A->0:',sp.factor(sp.limit(m,A,0)))
