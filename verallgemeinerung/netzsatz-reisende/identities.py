# exact: absorb newborn vaccination, immune/infected arrivals into the old model
from sympy import *
x,a,y,z,f,al,ka,ga,de,nu,mu,p,ea,ey,h=symbols('x a y z f alpha kappa gamma delta nu mu p ea ey h')
def old(x,a,y,z,f,ka,ga,nu,mu,T=1): return (mu*(T-x)+de*z-nu*x-x*f, x*f-(al+ka+mu)*a, al*a-(ga+mu)*y, ka*a+ga*y+nu*x-(de+mu)*z)
new=(mu*(1-p-ea-ey)-(mu+nu)*x+de*z-x*f, mu*ea+x*f-(al+ka+mu)*a, mu*ey+al*a-(ga+mu)*y, mu*p+ka*a+ga*y+nu*x-(de+mu)*z)
Z=1-x-a-y
print('sum zero:',simplify(sum(e.subs(z,Z) for e in new)))
r=[simplify((u.subs({ea:0,ey:0})-v).subs(z,Z)) for u,v in zip(new,old(x,a,y,z,f,ka+mu*p,ga+mu*p,nu+mu*p,mu*(1-p)))]; print('newborns:',r)
# import: subtract the steady population of arrivals
am=mu*ea/(al+ka+mu); ym=(mu*ey+al*am)/(ga+mu); zm=(ka*am+ga*ym)/(de+mu); T=1-am-ym-zm
q=p/T
sh={a:a+am,y:y+ym,z:z+zm}
ZT=T-x-a-y
o=old(x,a,y,z,f,ka+mu*q,ga+mu*q,nu+mu*q,mu*(1-q),T)
print('arrivals:',[simplify((u.subs(sh,simultaneous=True)-v).subs(z,ZT)) for u,v in zip(new,o)])
print('T:',factor(T)); print('births to x:',simplify(mu*(1-q)*T-(mu*(1-p-ea-ey)+de*zm)))
# control: wrong shift must fail
print('control:',[simplify((u.subs(sh,simultaneous=True)-v).subs(z,ZT)) for u,v in zip(new,old(x,a,y,z,f,ka,ga,nu+mu*q,mu*(1-q),T))]!=[0]*4)
