"""Deaths from the disease together with constant inflow into every compartment (vaccinated newborns, immune or infected
arrivals): subtracting the steady share of these inflows gives exactly the model without them. Notation: B/SATZ.md."""
from sympy import *
x,a,y,z,f,h,al,ka,ga,de,nu,mu,dA,dY,dZ,p,ea,ey=symbols('x a y z f h alpha kappa gamma delta nu mu dA dY dZ p ea ey',positive=True)
r,rho,e=al+ka+mu+dA,ga+mu+dY,de+mu+dZ
field=lambda x,a,y,z,B,p,ea,ey:(B-(mu+nu)*x+de*z-x*(f+h), mu*ea+x*(f+h)-r*a, mu*ey+al*a-rho*y, mu*p+ka*a+ga*y+nu*x-e*z)
am=mu*ea/r; ym=(mu*ey+al*am)/rho; zm=(mu*p+ka*am+ga*ym)/e
new=field(x,a+am,y+ym,z+zm,mu*(1-p-ea-ey),p,ea,ey); B1=mu*(1-p-ea-ey)+de*zm; old=field(x,a,y,z,B1,0,0,0)
print('shift exact:',[simplify(u-v) for u,v in zip(new,old)])
print('control (births unchanged):',[simplify(u-v) for u,v in zip(new,field(x,a,y,z,mu,0,0,0))]!=[0]*4)
x0=mu*(e-p*(mu+dZ))/(mu*e+nu*(mu+dZ)); z0=(nu*x0+mu*p)/e
print('state without infection:',[simplify(t) for t in field(x0,0,0,z0,mu*(1-p),p,0,0) if True][0].subs(f,0).subs(h,0).simplify(), simplify(mu*p+nu*x0-e*z0))
b=B1.subs({ea:0,ey:0}); print('newborns only: new births / mu =',factor(b/mu),'; x0 consistent:',simplify(b*e/((mu+nu)*e-de*nu)-x0))
# Newborns only, rescaled: x = s X, a = s A, y = s Y, z = s Z + mu p/e with s = B1/mu gives the model with births mu and
# unchanged rates; only the weights change, W_ij -> W_ij s_j (f and h are then the same force).
s=symbols('s',positive=True); s0=(b/mu)
l=[(t/s0) for t in field(s0*x,s0*a,s0*y,s0*z+mu*p/e,mu*(1-p),p,0,0)]
print('rescaled to births mu:',[simplify(u-v) for u,v in zip(l,field(x,a,y,z,mu,0,0,0))])
