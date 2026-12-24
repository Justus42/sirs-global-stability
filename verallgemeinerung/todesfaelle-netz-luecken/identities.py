"""Exact checks (sympy) of the formulas in SATZ.md. Every line must print True; the last block must print False."""
from sympy import *
p,mu,nu,ka,al,ga,de,da,dy,eta,f=symbols('p mu nu kappa alpha gamma delta d_a d_y eta f',positive=True)
ok=lambda name,e: print(f'{str(simplify(together(e))==0):5}  {name}')
rh,ro,eh=al+ka+da,ga+dy,de+eta
R=(p+rh)*(p+ro); N=(p+eh)*R-de*(ka*(p+ro)+al*ga)
# x' = -(mu+nu)x + de z - J etc. for deviations, p = d/dt + mu
J=symbols('J'); a=J/(p+rh); y=al*a/(p+ro); x,z=symbols('x z')
s=solve([(p+nu)*x-de*z+J,(p+eh)*z-ka*a-ga*y-nu*x],[x,z],dict=True)[0]
D=(p+nu)*(p+eh)-de*nu
ok('(2)  J = -G x, G = R D / N',-J/s[x]-R*D/N)
ok('(3)  D = p^2 + (eta+de+nu)p + eta nu',D-(p**2+(eh+nu)*p+eta*nu))
ok('(3)  D(-eta) = -de eta, D(-nu) = -de nu',D.subs(p,-eta)+de*eta+D.subs(p,-nu)+de*nu)
ok('     N(-eta) = de[(al+da-eta)(ga+dy-eta) - al ga]',N.subs(p,-eta)-de*((al+da-eta)*(ga+dy-eta)-al*ga))
ok('     N = (p+eta)R + de[(p+al+da)(p+ro) - al ga]',N-(p+eta)*R-de*((p+al+da)*(p+ro)-al*ga))
# reduction: f = f_1, so nu = f(de+eta-f)/(eta-f)
n0=f*(de+eta-f)/(eta-f)
def G(p,nu,ka,al,ga,de,da,dy,eta):
    R=(p+al+ka+da)*(p+ga+dy); return R*((p+nu)*(p+de+eta)-de*nu)/((p+de+eta)*R-de*(ka*(p+ga+dy)+al*ga))
d1=de+eta-f; k1=ka*de/d1; a1=rh-f-k1; g1=de*al*ga/(d1*a1); y1=ro-f-g1
ok('Lemma 1: same G after p -> p+f',G(p,n0,ka,al,ga,de,da,dy,eta)-G(p+f,n0-f,k1,a1,g1,d1,0,y1,0))
ok('Lemma 1: new d_y times al~ de~ equals N(-f)',y1*a1*d1-N.subs(p,-f))
ok('Lemma 1: (I1) is unchanged',(k1*(rh-ro)-a1*g1)*d1/de-(ka*(rh-ro)-al*ga))
ok('Lemma 1: (I2) reads kappa(de+eta-ro) <= al ga',(k1*(d1-(ro-f))-a1*g1)*d1/de-(ka*(eh-ro)-al*ga))
# section 3, direct form: y~ = (al~/al) y, z~ = (de/de~) z turns the city into the new one, Lambda and a, x unchanged
xx,aa,yy,zz,La=symbols('x a y z Lambda',positive=True)
def field(x,a,y,z,J,La,mu,nu,ka,al,ga,de,da,dy,eta): return [La-(mu+nu)*x+de*z-J,J-(mu+al+ka+da)*a,al*a-(mu+ga+dy)*y,ka*a+ga*y+nu*x-(mu+de+eta)*z]
old=field(xx,aa,yy,zz,J,La,mu,n0,ka,al,ga,de,da,dy,eta); neu=field(xx,aa,a1/al*yy,de/d1*zz,J,La,mu+f,n0-f,k1,a1,g1,d1,0,y1,0)
for i,(c,nm) in enumerate(zip([1,1,a1/al,de/d1],'xayz')): ok("Lemma 1: equation for %s' in the new units"%nm,c*old[i]-neu[i])
# gamma = 0, already shifted: E2 = f_2 - f_1, roots m, l of (p+E)(p+r)-c
m,l,r,E,E2,c,nt=symbols('m l r E E2 c nt',positive=True)
c0=(E-m)*(r-m); l0=E+r-m
ok('gamma=0: (p+E)(p+r)-c = (p+m)(p+l)',(p+E)*(p+r)-c0-(p+m)*(p+l0))
Gz=p*(p+r)*(p+E+nt)/((p+m)*(p+l0))
b1=m*(r-m)/(l0-m); b2=l0*(l0-r)/(l0-m)
ok('(4)  G = p + c p/((p+m)(p+l)) + nt[1 - b1/(p+m) - b2/(p+l)]',Gz-(p+c0*p/((p+m)*(p+l0))+nt*(1-b1/(p+m)-b2/(p+l0))))
# general gamma, fast waning: roots l1,l2,l3 and r1=r^, r2=ro^
l1,l2,l3,r1,r2=symbols('l1 l2 l3 r1 r2',positive=True); e=l1+l2+l3-r1-r2; R=(p+r1)*(p+r2); P3=(p+l1)*(p+l2)*(p+l3)
c3=(l3-r1)*(l3-r2); n1=E2-l2; B=lambda i,j,k:i*(r1-i)*(r2-i)/((j-i)*(k-i))
ex=p+c3*p/((p+l1)*(p+l3))+(n1-(e-l2))-((n1*B(l1,l2,l3)-(e-l2)*l1)/(p+l1)+n1*B(l2,l1,l3)/(p+l2)+n1*B(l3,l1,l2)/(p+l3))
ok('(6)  decomposition',p*R*(p+E2)/P3-ex)
ok('(6)  value of the constant part',ex-p-c3*p/((p+l1)*(p+l3))-p/(p+l1)*(n1*R/((p+l2)*(p+l3))-(e-l2)))
ok('(7)  c3 l2 = r1 r2 l2 - l1 l2 l3 + (e-l2) l2 l3',c3*l2-(r1*r2*l2-l1*l2*l3+(e-l2)*l2*l3))
# storage function of a pair: xi, M, S
xi,M,s,k,be,q=symbols('xi M s k beta q',positive=True); u=symbols('u')
Yl,Ym=symbols('Y_l Y_m'); dl=l*(s-Yl)+mu*(1-Yl); dm=m*(s-Ym)+mu*(1-Ym)
X=1+k*(Ym-Yl)/(l-m); M0=(l*Yl-m*Ym)/(l-m); Bq=s-M0
ok("pair: xi' = -kB - mu(xi-1)",k*(dm-dl)/(l-m)+k*Bq+mu*(X-1))
ok("pair: M0' = (l+m)B - (lm/k)(xi-1) - mu(M0-1)",(l*dl-m*dm)/(l-m)-(l+m)*Bq+l*m/k*(X-1)+mu*(M0-1))
# section 7c: fast equilibrium, k_b, H
b,ph,L,n1,D0,w_,S_=symbols('b phi L n_1 D_0 omega S',positive=True); sg=symbols('s')
th=lambda q:(n1+L*q)/(D0+n1+(D0+1)*L*q); be_=(D0+n1)/((D0+1)*L); sub={L:1/b,n1:1/b**2,D0:1/b**3}
ok('7c: theta(phi)/theta(1)',(th(ph)/th(1)-(1+b*ph)*(1+be_)/((1+b)*(ph+be_))).subs(sub)); ok('7c: beta',be_.subs(sub)-b*(1+b)/(1+b**3))
dx,dA,E0=symbols('dx da E0'); X0=1; sol=solve([sg*dx+(n1+L*ph)*dx+L*ph*X0-D0*(-dx-dA),sg*dA-L*ph*dx-L*ph*X0+dA],[dx,dA],dict=True)[0]
ok('7c: H(s), for d(phi)/phi = 1',sol[dA]/(L*ph*X0)-(sg+D0+n1)/((sg+D0+n1+L*ph)*(sg+1)+D0*L*ph))
E0=D0+n1+L*ph; ok('7c: |denominator|^2',expand((E0+D0*L*ph-w_**2)**2+w_**2*(1+E0)**2)-(w_**4+w_**2*(1+E0**2-2*D0*L*ph)+(E0+D0*L*ph)**2))
print('controls (must be False):')
ok('Lemma 1 with nu instead of nu-f',G(p,n0,ka,al,ga,de,da,dy,eta)-G(p+f,n0,k1,a1,g1,d1,0,y1,0))
ok('(6) with n1 = E2 - e',p*R*(p+E2)/P3-ex.subs(E2,E2-e+l2))
ok("Lemma 1, equation for z' with de instead of de~",old[3]-field(xx,aa,a1/al*yy,zz,J,La,mu+f,n0-f,k1,a1,g1,d1,0,y1,0)[3])
