"""Symbolic check of the one-city identity behind Theorem 5.1 and of the perturbation formulas in section 7 (written from the text only)."""
import sympy as sp
y,N,m,g,rho,F,yd=sp.symbols('y N m gamma rho F yd',positive=True); x=N-y
H=-sp.log(x)-(m/N)*sp.log(y/x); gp=-1/N+(m/N**2)*sp.log(m/(N-m)); l=sp.log(y/x)-sp.log(m/(N-m))
R=((y-m)/x-(m/N)*l)/N; dy=x*F-g*y; dN=rho-g*y
lhs=F*(1-m/y); rhs=sp.diff(H,y)*dy+(sp.diff(H,N)-gp)*dN+rho*R+g*((m/N**2)*y*l+(y-m)/N)
z=lambda e: sp.simplify(sp.expand_log(sp.expand(e),force=True))
print('identity F(1-m/y):',z(lhs-rhs))
print('R at y=m:',sp.simplify(R.subs(y,m)),' dR/dy-(y-m)/(x^2 y):',sp.simplify(sp.diff(R,y)-(y-m)/(x**2*y)))
print('(y l)\'\'-(1/y+2/x+y/x^2):',sp.simplify(sp.diff(y*l,y,2)-(1/y+2/x+y/x**2)))
print('tangent term:',sp.simplify((m/N**2)*(N/(N-m))*(y-m)+(y-m)/N-(y-m)/(N-m)))
# section 7, one row of the network: y=ys+v, C=P*v from t0 on, h as in the text (all scalars at a fixed time)
ys,xs,Fs,v,Wv,C,h=sp.symbols('ys xs Fs v Wv C h'); xi=-v-g*C+h
vd=(xs+xi)*(Fs+Wv)-g*(ys+v); eq=xs*Fs-g*ys
print('perturbation:',sp.expand(vd-eq-(xs*Wv-(g+Fs)*v-Fs*g*C+Fs*h+xi*Wv)))
