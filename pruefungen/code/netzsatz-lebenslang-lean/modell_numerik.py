# Lebenslange Immunitaet (delta=0 in manchen oder allen Staedten, dort mu>0). Unabhaengige Numerik: Modell direkt aus dem Klartext, lokale Stabilitaet und Langzeitverlauf.
import numpy as np, sys
from scipy.integrate import solve_ivp
rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2])
def Gam(p): return (p['g']+p['m'])*(p['a']+p['k']+p['m'])/(p['a']+p['g']+p['m'])
def cond(p,which):
    a,k,g,d,v,m=(p[c] for c in 'akgdvm'); G=Gam(p)
    simple=(k<=g)|(d+v<=g)|(d==0)
    c1=(k>g)&(d*(k-v)<=G*(v+m+d)); c2=(k>g)&(v<=g)&(d*(k-v)<=(g-v)*(a+k-v))
    return simple if which=='simple' else (k<=g)|c1|c2
def draw(n,which):
    while True:
        p={c:10**rng.uniform(-2.5,1.5,n) for c in 'akgdvm'}
        p['m']=np.where(rng.random(n)<.5,0,p['m']*.1); p['v']=np.where(rng.random(n)<.2,0,p['v'])
        p['k']=np.where(rng.random(n)<.15,0,p['k'])
        z=rng.random(n)<rng.choice([.3,.6,1.]); z[rng.integers(n)]=True   # mindestens eine Stadt mit delta=0
        p['d']=np.where(z,0,p['d']); p['m']=np.where(z,10**rng.uniform(-3,.5,n),p['m'])
        if cond(p,which).all(): return p
redo=0
def solve(f,span,u0,**kw):
    # In tiefen Taelern zwischen zwei Wellen fallen a, y unter die Toleranz und werden rechnerisch negativ,
    # dann laeuft die Loesung davon. In diesem Fall mit log a, log y neu rechnen.
    global redo
    so=solve_ivp(f,span,u0,**kw)
    if so.status==0 and np.isfinite(so.y).all() and so.y.min()>-1e-9: return so
    redo+=1; n=len(u0)//4; print('Taltiefe: neu mit log a, log y')
    lift=lambda w: np.concatenate([w[:n],np.exp(w[n:3*n]),w[3*n:]])
    def g(t,w):
        u=lift(w); d=f(t,u); d[n:3*n]/=u[n:3*n]; return d
    w0=np.array(u0,float); w0[n:3*n]=np.log(np.maximum(w0[n:3*n],1e-12))
    so=solve_ivp(g,span,w0,method='LSODA',rtol=1e-9,atol=1e-11)
    so.y=np.apply_along_axis(lift,0,so.y); print('  kleinstes a+y:',(so.y[n:2*n]+so.y[2*n:3*n]).min(),'Status',so.status); return so
def rhs(p,A,B):
    a,k,g,d,v,m=(p[c] for c in 'akgdvm')
    def f(t,u):
        x,aa,y,z=u.reshape(4,-1); F=A@aa+B@y
        return np.concatenate([m*(1-x)+d*z-v*x-x*F, x*F-(a+k+m)*aa, a*aa-(g+m)*y, k*aa+g*y+v*x-(d+m)*z])
    return f
only3=0; ext=0; dext=0; bad=0; mx=-9; nt=0; dist=0; imp=0
for it in range(N if len(sys.argv)<4 else int(sys.argv[3])):
    n=int(rng.integers(1,5)); which='simple' if it%2 else 'cov'; p=draw(n,which)
    s=cond(p,'simple'); c=cond(p,'cov'); assert (c|~s).all(); imp+=(c&~s).any(); only3+=((p['d']==0)&(p['k']>p['g'])&(p['v']>p['g'])).any()
    a,k,g,d,v,m=(p[q] for q in 'akgdvm')
    A=10**rng.uniform(-3,1,(n,n))*(rng.random((n,n))<.6); B=10**rng.uniform(-3,1,(n,n))
    x0=(d+m)/(d+m+v); r=a+k+m
    K=x0[:,None]*(A/r+B*a/(r*(g+m))); R=max(abs(np.linalg.eigvals(K)))
    tgt=10**rng.uniform(.05,1.7); A*=tgt/R; B*=tgt/R
    # Gleichgewicht: Festpunkt J
    G=Gam(p); H=G*(v+m+d)/(G+d)          # J=H(x0-x), aa=J/r, y=a*aa/(g+m)
    M=A/r+B*a/(r*(g+m)); J=H*x0*.9
    for _ in range(200000):
        F=M@J; Jn=H*x0*F/(H+F)
        if np.max(abs(Jn-J)/Jn)<1e-14: J=Jn;break
        J=Jn
    x=x0-J/H; aa=J/r; y=a*aa/(g+m); z=1-x-aa-y; e=np.concatenate([x,aa,y,z]); f=rhs(p,A,B)
    if np.max(abs(f(0,e)))>1e-9 or e.min()<0: print('EQ?',np.max(abs(f(0,e))),e.min()); bad+=1
    # Jacobi im (x,a,y)
    F=A@aa+B@y; I=np.eye(n); D=np.diag
    Jm=np.block([[D(-m-v-d-F),D(-d)-x[:,None]*A,D(-d)-x[:,None]*B],[D(F),x[:,None]*A-D(r),x[:,None]*B],[0*I,D(a),D(-(g+m))]])
    ev=np.linalg.eigvals(Jm); rel=max(ev.real)/max(abs(ev)); mx=max(mx,rel)
    if rel>=0: bad+=1; print('UNSTABLE',p)
    if it<N//10:
        u0=rng.dirichlet(np.ones(4)*.5,n).T.copy(); eps=1e-6
        u0[:,0]=[1-eps,eps,0,0]; T=60/abs(max(ev.real))
        so=solve(f,(0,T),u0.ravel(),method='LSODA',rtol=1e-9,atol=1e-13); nt+=1
        dd=np.max(abs(so.y[:,-1]-e)); dist=max(dist,dd)
        if not dd<=1e-5 or so.status!=0: bad+=1; print('NOCONV',dd,T)
        # R0<1: Aussterben
        A2,B2=A*.8/tgt,B*.8/tgt
        J0=np.block([[A2*x0[:,None]-D(r),B2*x0[:,None]],[D(a),D(-(g+m))]]); T=60/min(abs(max(np.linalg.eigvals(J0).real)),(d+m).min(),(d+m+v).min())
        so=solve(rhs(p,A2,B2),(0,T),u0.ravel(),method='LSODA',rtol=1e-9,atol=1e-13); ext+=1
        dd=np.max(abs(so.y[:,-1]-np.concatenate([x0,0*x0,0*x0,1-x0]))); dext=max(dext,dd)
        if not dd<=1e-5 or so.status!=0: bad+=1; print('NOEXT',dd,T)
print('neu gerechnet',redo,'N',N,'mit Stadt, die nur Fall 3 erfuellt',only3,'Aussterbe-Verlaeufe',ext,'Endabstand',dext,'nur zweite Fassung',imp,'max Re/|ev|',mx,'Verlaeufe',nt,'groesster Endabstand',dist,'Verstoesse',bad)
