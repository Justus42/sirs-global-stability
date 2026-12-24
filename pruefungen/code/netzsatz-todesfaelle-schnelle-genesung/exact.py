"""Exact re-derivation (sympy), written by the reviewer from the model, not from the author's file."""
import sympy as sp
p,al,ka,ga,de,nu,et,da,dy,mu,l=sp.symbols('p alpha kappa gamma delta nu eta d_a d_y mu ell',positive=True)
R=al+ka+da; P=ga+dy; E0=de+et
bad=[]
def ok(n,x):
    r=sp.simplify(sp.together(sp.expand(x)))==0; print(('ok  ' if r else 'FAIL'),n); 
    if not r: bad.append(n)
# transfer function from the model, general nu, eta: extra term nu*eta
xh,ah,yh,zh,J=sp.symbols('x a y z J')
sol=sp.solve([p*ah-J+R*ah,(p+P)*yh-al*ah,(p+E0)*zh-ka*ah-ga*yh-nu*xh,(p+nu)*xh-de*zh+J],[xh,ah,yh,zh],dict=True)[0]
N=sp.expand((p+E0)*(p+R)*(p+P)-de*(ka*(p+P)+al*ga))
ok('(3) general: x/J=-N/(R P (p(p+E)+nu eta))',sol[xh]/J+N/((p+R)*(p+P)*(p*(p+E0+nu)+nu*et)))
ok('N(0)',N.subs(p,0)-(et*R*P+de*(da*P+al*dy)))
ok('N(-rho)',N.subs(p,-P)+de*al*ga)
ok('N(-r)',N.subs(p,-R)-de*(ka*(R-P)-al*ga))
ok('N(-e)',N.subs(p,-E0)-de*(ka*(E0-P)-al*ga))
# pairs, with free roots
m,l2,l3,k,r,rh,eh=sp.symbols('m l2 l3 k r rho e',positive=True)
A0=r*rh*eh-m*l2*l3
S=m+l2+l3-r-rh-eh
NN=(p+m)*(p+l2)*(p+l3)
diff=sp.Poly(sp.expand((p+r)*(p+rh)*(p+eh)-NN),p)   # must be linear in p when S=0
print('p^2 coefficient', sp.simplify(diff.coeff_monomial(p**2)+S)==0)
D1,D0=diff.coeff_monomial(p),diff.coeff_monomial(1)
sub={eh:m+l2+l3-r-rh}
c2=(eh-l2)*(r-l2)*(rh-l2)/(l3-l2); c3=(eh-l3)*(r-l3)*(rh-l3)/(l2-l3)
ok('c2+c3',(c2+c3-D1).subs(sub)); ok('c2 l3+c3 l2=A0',(c2*l3+c3*l2-D0).subs(sub)); ok('A0',(D0-A0).subs(sub))
b=lambda q,o:q*(r-q)*(rh-q)/((o[0]-q)*(o[1]-q))
ok('c2 via b',c2-b(l2,(m,l3))*(l2-eh)*(l2-m)/l2); ok('c3 via b',c3-b(l3,(m,l2))*(l3-eh)*(l3-m)/l3)
ok('G1',(p*(p+r)*(p+rh)/NN-1+b(m,(l2,l3))/(p+m)+b(l2,(m,l3))/(p+l2)+b(l3,(m,l2))/(p+l3)))
# pair motion + storage, both beta branches
s,Yl,Ym,L,sg=sp.symbols('s Y_l Y_m L sigma',positive=True)
for name,be,q in (('k<=l',L/k,L/k),('k>=l',(L+m-L*m/k)/k,1)):
    X=1+k*(Ym-Yl)/(L-m); M=(L*Yl-m*Ym)/(L-m)+be*X; d=1+be; B=s-M+be*X; W=d/M-1
    dt=lambda f:sp.diff(f,Yl)*(L*(s-Yl)+mu*(1-Yl))+sp.diff(f,Ym)*(m*(s-Ym)+mu*(1-Ym))
    Sd=sg*dt(X)/k+k/(L*m)*(1-d/M)*dt(M)
    ok('-S\' '+name,-Sd-(sg*B+W*(B/q-(X-1))+mu*sg*(X-1)/k+mu*k/(L*m)*(M-d)**2/M))
# case I
e,j,ep,sig,sta=sp.symbols('e j epsilon sigma sigma_star',positive=True)
sx=(-R*ah+de*zh)/p        # x+a deviation, nu=0
sl=sp.solve([(p+P)*yh-al*ah,(p+E0)*zh-ka*ah-ga*yh],[yh,zh],dict=True)[0]
qq=sp.expand(R*(p+P)*(p+E0)-de*(ka*(p+P)+al*ga))
ok('q~',sx.subs(sl)/ah+qq/(p*(p+P)*(p+E0)))
ok('q~(0)=N(0)',qq.subs(p,0)-N.subs(p,0)); ok('q~(-rho)',qq.subs(p,-P)+de*al*ga); ok('q~(-e)=N(-e)',qq.subs(p,-E0)-N.subs(p,-E0))
n1,n2=sp.symbols('n1 n2',positive=True)
m1=n1*(rh-n1)*(eh-n1)/(n2-n1); m2=n2*(rh-n2)*(eh-n2)/(n1-n2)
# coefficient of p^1.. : remainder must vanish when p(p+rho)(p+e) divided; check with free rho,e
ok('partial fractions I',p*(p+rh)*(p+eh)/((p+n1)*(p+n2))-(p+m1/n1+m2/n2-m1/(p+n1)-m2/(p+n2)))
g0=mu+m1/n1+m2/n2-m1/(mu+n1)-m2/(mu+n2)
ok('g0=G(mu)',g0-mu*(mu+rh)*(mu+eh)/((mu+n1)*(mu+n2)))
h=lambda t:t-1-sp.log(t)
ok('(8)',sp.expand_log(sp.log(s)+j/s-j+h(j/e)-h(j/s/e),force=True)-(e-1)*(1/s-1)-(j-e)*(1/s-1)*(1-1/e))
# frozen region
v,t,u=sp.symbols('varpi t u',positive=True)
so=v+ep*t; ee=1-t; jj=u*s*ee
ex=(ee-1)*(1/s-1)+(jj-ee)*(1/s-1)*(1-1/ee)-(jj-ee)*(1/so-1)*(1-1/ee)-(ee-1)*(1/v-1)
ok('frozen region',ex-(-u*t*(1-s/so)+t*(1/v-1/so)))
# statement L of [E]: Re P(i w)>0, all rates; numerator coefficients
w,mx=sp.symbols('w mu_x',positive=True); mr,mp_,mz=sp.symbols('m1 m2 m3',nonnegative=True)
rr=al+ka+mr; rp=ga+mp_; ez=de+mz
# P=N/((lam+rho)D)
lam=sp.I*w
num=(lam+ez)*(lam+rr)*(lam+rp)-de*(ka*(lam+rp)+al*ga); den=(lam+rp)*((lam+mx+nu)*(lam+ez)-de*nu)
q=sp.Poly(sp.expand(sp.re(sp.expand(num*sp.conjugate(den)))),w)
print('Re P numerator: powers',[mm[0] for mm in q.monoms()],'all coefficients positive:',all(all(c>0 for c in sp.Poly(co,al,ka,ga,de,nu,mx,mr,mp_,mz).coeffs()) for co in q.coeffs()))
print('FAILED' if bad else 'all identities hold',bad)
