"""Exact checks (sympy), written by the reviewer: shift 4a, x0, G0, both weighted sums for a full 2-city network, closed cities."""
import sympy as sp
bad=[]
def ok(n,e):
    r=sp.simplify(sp.together(sp.expand(e)))==0; print('ok  ' if r else 'FAIL',n); (None if r else bad.append(n))
P=lambda s:sp.symbols(s,positive=True)
def city(i): return dict(zip('mu nu de al ka ga dA dY dZ p'.split(),P([f'{n}{i}' for n in 'mu nu de al ka ga dA dY dZ p'.split()])))
C=[city(0),city(1)]; WA=sp.Matrix(2,2,P('A00 A01 A10 A11')); WI=sp.Matrix(2,2,P('I00 I01 I10 I11'))
S=[P(f'x{i} a{i} y{i} z{i}') for i in(0,1)]
def rates(c): return c['al']+c['ka']+c['mu']+c['dA'],c['ga']+c['mu']+c['dY'],c['de']+c['mu']+c['dZ']
def field(S,WA,WI,ps):
    out=[]
    for i,c in enumerate(C):
        x,a,y,z=S[i]; r,rh,e=rates(c); F=sum(WA[i,j]*S[j][1]+WI[i,j]*S[j][2] for j in(0,1)); q=ps[i]
        out.append((c['mu']*(1-q)-(c['mu']+c['nu'])*x+c['de']*z-x*F, x*F-r*a, c['al']*a-rh*y, c['mu']*q+c['ka']*a+c['ga']*y+c['nu']*x-e*z))
    return out
sg=[1-c['p']*(c['mu']+c['dZ'])/rates(c)[2] for c in C]; zm=[c['mu']*c['p']/rates(c)[2] for c in C]
f=field(S,WA,WI,[c['p'] for c in C]); D=sp.diag(*sg)
N0=field([(x/s,a/s,y/s,(z-m)/s) for (x,a,y,z),s,m in zip(S,sg,zm)],WA*D,WI*D,[0,0])
for i in(0,1):
    for k,n in enumerate('xayz'): ok(f'shift, two cities coupled: {n}{i}',f[i][k]/sg[i]-N0[i][k])
def x0(c,p):
    e=rates(c)[2]; return c['mu']*(e-p*(c['mu']+c['dZ']))/(c['mu']*e+c['nu']*(c['mu']+c['dZ']))
c=C[0]; r,rh,e=rates(c); z0=(c['mu']*c['p']+c['nu']*x0(c,c['p']))/e
ok('x0 = sigma X0',x0(c,c['p'])-sg[0]*x0(c,0)); ok('free state x',f[0][0].subs({S[0][0]:x0(c,c['p']),S[0][3]:z0,S[0][1]:0,S[0][2]:0,S[1][1]:0,S[1][2]:0}))
ok('free state z',f[0][3].subs({S[0][0]:x0(c,c['p']),S[0][3]:z0,S[0][1]:0,S[0][2]:0}))
J,x,z=P('J x z'); a=J/r; y=c['al']*a/rh; so=sp.solve([c['mu']*(1-c['p'])-(c['mu']+c['nu'])*x+c['de']*z-J,c['mu']*c['p']+c['ka']*a+c['ga']*y+c['nu']*x-e*z],[x,z],dict=True)[0]
G0=(e-c['de']*(c['ka']*rh+c['al']*c['ga'])/(r*rh))/((c['mu']+c['nu'])*e-c['de']*c['nu']); ok('x = x0 - G0 J',so[x]-x0(c,c['p'])+G0*J)
d=c['de'];n=c['nu'];g=c['ga'];rc=c['al']+c['ka']; ac=J/rc; ok('closed: x = x0 - G0 J',sp.solve(d*(1-x-ac-c['al']*ac/g)-n*x-J,x)[0]-d/(d+n)+(rc+d+d*c['al']/g)/(rc*(d+n))*J)
# weighted sums, n=2, u eliminated by its defining equations: treat th^Y, u as given, W^A column sums from them
lam,q,R0=P('lambda q R0'); u=P('u0 u1'); X=P('X0 X1')     # q=1-eps
for name,la,qq in(('5.4 (5)',lam,q),('5.3 (3)',0,1)):
    tY=[qq*sum(u[i]*X[i]*WI[i,j] for i in(0,1))/(rates(C[j])[1]+la) for j in(0,1)]
    if la!=0: tA=u; sub={WA[0,j]:((rates(C[j])[0]+la)*u[j]-C[j]['al']*tY[j]-qq*u[1]*X[1]*WA[1,j])/(qq*u[0]*X[0]) for j in(0,1)}
    else: tA=[R0*v for v in u]; sub={WA[0,j]:(rates(C[j])[0]*R0*u[j]-C[j]['al']*tY[j]-u[1]*X[1]*WA[1,j])/(u[0]*X[0]) for j in(0,1)}
    L=sum(tA[j]*S[j][1]+tY[j]*S[j][2] for j in(0,1)); dL=sum(tA[j]*f[j][1]+tY[j]*f[j][2] for j in(0,1))
    F=[sum(WA[i,j]*S[j][1]+WI[i,j]*S[j][2] for j in(0,1)) for i in(0,1)]
    rh_=sum(u[i]*F[i]*(S[i][0]-qq*X[i]) for i in(0,1))+la*L if la!=0 else sum(u[i]*F[i]*(R0*S[i][0]-X[i]) for i in(0,1))
    ok(name,(dL-rh_).subs(sub))
    if la!=0: r_=sp.simplify((dL-rh_+la*L/20).subs(sub))==0; print('control (wrong rate) must be False:',r_)
print('FAILED' if bad else 'all hold',bad)
