"""Reviewer's own exact checks for SATZ.md (sympy). Every line must print True; the controls must print False."""
from sympy import *
x,a,y,z=symbols('x a y z',positive=True); al,ka,ga,de,nu,mu,p,ea,ey,F=symbols('alpha kappa gamma delta nu mu p ea ey F',positive=True)
def field(x,a,y,z,F,r):                       # full model (1); F = f + h, total force
    al,ka,ga,de,nu,mu,p,ea,ey=r
    return Matrix([mu*(1-p-ea-ey)-(mu+nu)*x+de*z-x*F, mu*ea+x*F-(al+ka+mu)*a, mu*ey+al*a-(ga+mu)*y, mu*p+ka*a+ga*y+nu*x-(de+mu)*z])
R=(al,ka,ga,de,nu,mu,p,ea,ey)
zero=lambda M: all(simplify(e)==0 for e in M)
S=field(x,a,y,z,F,R); print('mass conserved      ',simplify(sum(S).subs(z,1-x-a-y))==0)
# statement 1
def newborn(k): return zero((field(x,a,y,z,F,(al,ka,ga,de,nu,mu,p,0,0))-field(x,a,y,z,F,(al,ka+mu*p,ga+mu*p,nu+k*mu*p,0,0,0,0,0)[:3]+(de,nu+k*mu*p,mu*(1-p),0,0,0))).subs(z,1-x-a-y))
print('1: same vector field',newborn(1),'  control',newborn(0))
X=(de+mu*(1-p))/(de+mu+nu); m2=mu*(1-p); n2=nu+mu*p
print('1: X unchanged      ',simplify(X-(de+m2)/(de+m2+n2))==0, '  durations', simplify((ka+mu*p)+m2-(ka+mu))==0)
df={x:X,a:0,y:0,z:1-X}; print('1: X is the infection-free equilibrium',zero(field(x,a,y,z,0,(al,ka,ga,de,nu,mu,p,0,0)).subs(df)))
# statement 3: infected arrivals
r=al+ka+mu; g=ga+mu; am=mu*ea/r; ym=(mu*ey+al*am)/g; zm=(ka*am+ga*ym)/(de+mu); T=1-am-ym-zm
A_,Y_,Z_=symbols('A_ Y_ Z_')
sh=field(x,A_+am,Y_+ym,Z_+zm,F,R)
tgt=Matrix([mu*(T-p)-(mu+nu)*x+de*Z_-x*F, x*F-r*A_, al*A_-g*Y_, mu*p+ka*A_+ga*Y_+nu*x-(de+mu)*Z_])   # total T, share p/T vaccinated
print('3: shift            ',zero(sh-tgt),'  condition (3)',simplify(de*T+mu*(T-p)-(mu*(1-p-ea-ey)+de*(zm+T)))==0)
# T = 0 only if eps = 1 and nobody recovers
print('3: mu(1-T) = mu*eps - delta*z_m',simplify(mu*(1-T)-mu*(ea+ey)+de*zm)==0)
# derivative of V in one city, J arbitrary
s,e,v,j,c,q,Js,as_,rr=symbols('s e v j c q Js as rr',positive=True); W=symbols('W')     # W = x'+J
h=lambda t:t-1-log(t)
lhs=c*((1-1/s)*(W-Js*j)+(1-1/e)*(Js*j-Js*e))+q*(1-1/v)*(e-v)
rhs=c*(1-1/s)*W-c*Js*log(s)-c*Js*h(j/e)-q*h(e/v)+c*Js*h(j/s)-c*Js*h(e)+q*h(e)-q*h(v)
print("3: formula for V'   ",simplify(expand_log(lhs-rhs,force=True))==0)
# local stability: Re H on the imaginary axis
w,AA=symbols('omega A',positive=True); H=(I*w+rr+de*(1+al/(I*w+g)))/(I*w+AA)
g_=symbols('g',positive=True); H=(I*w+rr+de*(1+al/(I*w+g_)))/(I*w+AA)
num=AA*(rr+de)+w**2+de*al*(AA*g_-w**2)/(g_**2+w**2)
print('3: Re H             ',simplify(re(expand(simplify((H+conjugate(H))/2*(AA**2+w**2))))-num)==0)
