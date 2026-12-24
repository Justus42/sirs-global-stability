"""Symbolic check of the algebra in the one-city inequality."""
import sympy as sp
y,N,m,g,rho,yp=sp.symbols('y N m gamma rho yp',positive=True)
x=N-y; xm=N-m
Np=rho-g*y                                   # N' = rho - gamma*y
F=(yp+g*y)/x
H=-sp.log(x)-(m/N)*sp.log(y/x)               # H_y = (1-m/y)/x
G1=-1/N+(m/N**2)*sp.log(m/xm)                # derivative of the added function of N
ell=sp.log(y/x)-sp.log(m/xm)
R=((y-m)/x-(m/N)*ell)/N
lhs=F*(1-m/y)-(sp.diff(H,y)*yp+sp.diff(H,N)*Np)+G1*Np
rhs=rho*R+g*((m/N**2)*y*ell+(y-m)/N)
pt={y:sp.Rational(1,7),N:sp.Rational(3,5),m:sp.Rational(1,5),g:sp.Rational(7,3),rho:sp.Rational(2,9),yp:sp.Rational(-1,11)}
print('step 1 identity :',sp.simplify(sp.expand_log(sp.expand(lhs-rhs),force=True)), sp.N((lhs-rhs).subs(pt),30))
print("step 2 R(m)=0   :",sp.simplify(R.subs(y,m)),"  R' - (y-m)/(x^2 y) =",sp.simplify(sp.diff(R,y)-(y-m)/(x**2*y)))
f=y*ell
print("step 3 (y l)''  :",sp.simplify(sp.diff(f,y,2)-(1/y+2/x+y/x**2)),"  tangent at m:",sp.simplify(sp.diff(f,y).subs(y,m)-N/xm))
print("step 3 slope    :",sp.simplify(m/(N*xm)+1/N-1/xm))
