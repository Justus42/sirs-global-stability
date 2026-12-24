"""Whole theorem on random mixed networks with vaccinated newborn (hint, not proof). usage: sim.py seed networks part
part th: cities (A),(B),(C),(D),closed mixed -> Theorem 1.  part un: any rates, R0<1 with nu=0|eta=0|delta=0 everywhere -> Theorem 2.
part open: at least one city of the open cases, R0>1 (no theorem).  part st: 5.3, largest deviation / d for small starts at R0<=1.
part eq: any rates: number of equilibria from many starts of the fixed-point map, sign of residual, eigenvalues, R0<=1: none."""
import sys,time,numpy as np
from scipy.integrate import solve_ivp
np.seterr(all='ignore'); rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2]); part=sys.argv[3]
U=lambda w=3.:float(np.exp(rng.uniform(-w,w))); on=lambda q:float(rng.random()<q)
def city(k):
    while True:
        c=dict(mu=U(3)*np.exp(-rng.uniform(0,3)),al=U(),ka=U()*on(.85),ga=U()*on(.9),de=U()*on(.9),nu=U()*on(.6),p=rng.choice([0,1,rng.random()],p=[.2,.3,.5]),dA=U()*on(.7),dY=U()*on(.6),dZ=U()*on(.5))
        if k=='A': c.update(dA=0.,dY=0.,dZ=0.)
        if k=='closed': c.update(mu=0.,dA=0.,dY=0.,dZ=0.)
        if k=='C': c['de']=0.
        if c['ga']+c['mu']<=0 or c['de']+c['mu']*(1-c['p'])<=1e-3: continue
        A=c['dA']+c['dY']+c['dZ']==0; I1=c['ka']*(c['al']+c['ka']+c['dA'])<=c['ka']*(c['ga']+c['dY'])+c['al']*c['ga']; I2=c['ka']*c['de']<=c['ka']*(c['ga']+c['dY'])+c['al']*c['ga']
        half=c['nu']==0 or c['dZ']==0; B=c['ga']>0 and (c['nu']==0 or c['dZ']==0 and (I1 or I2)); D=c['ga']>0 and not I1 and half and (c['nu']==0 or I2)
        assert B==(c['ga']>0 and (I1 and half or D))
        if k=='B' and not (B and I1): continue
        if k=='D' and not (D and not A and c['de']>0): continue
        if k=='open' and (A or B or c['de']==0): continue
        if k=='cond' and not (half or c['de']==0): continue
        return c
def build(kinds):
    cs=[city(k) for k in kinds]; P={k:np.array([c[k] for c in cs],float) for k in cs[0]}; n=len(cs)
    P['r']=P['al']+P['ka']+P['mu']+P['dA']; P['rh']=P['ga']+P['mu']+P['dY']; P['e']=P['de']+P['mu']+P['dZ']
    M=[np.linalg.inv(np.array([[-(P['mu'][i]+P['nu'][i]),P['de'][i]],[P['nu'][i],-P['e'][i]]])) if P['mu'][i]>0 else None for i in range(n)]
    x0=np.array([-(M[i]@[P['mu'][i]*(1-P['p'][i]),P['mu'][i]*P['p'][i]])[0] if M[i] is not None else P['de'][i]/(P['de'][i]+P['nu'][i]) for i in range(n)]); P['x0']=x0; P['z0']=(P['mu']*P['p']+P['nu']*x0)/P['e']
    WA=np.exp(rng.normal(0,1.5,(n,n)))*(rng.random((n,n))<.5); WI=np.exp(rng.normal(0,1.5,(n,n)))*(rng.random((n,n))<.5)
    m=rng.integers(0,3); ring=np.roll(np.eye(n),1,0)*np.exp(rng.normal(0,1,(n,n)))
    if m==0: WA=ring+WA
    elif m==1: WA*=0; WI=ring+WI
    else: WA=ring*(rng.random(n)<.5); WI=ring-WA
    return P,WA,WI
def Kmat(P,WA,WI): return P['x0'][:,None]*(WA/P['r']+WI*P['al']/(P['r']*P['rh']))
rad=lambda K:abs(np.linalg.eigvals(K)).max()
def rhs(P,WA,WI):
    n=len(P['mu']); c0=P['mu']*(1-P['p']); c1=P['mu']*P['p']; xx=P['mu']+P['nu']
    def f(t,u):
        x,a,y,z=u.reshape(4,n); J=x*(WA@a+WI@y); return np.concatenate([c0-xx*x+P['de']*z-J,J-P['r']*a,P['al']*a-P['rh']*y,c1+P['ka']*a+P['ga']*y+P['nu']*x-P['e']*z])
    return f
def jac(P,WA,WI):
    n=len(P['mu']); d=np.diag; O=np.zeros((n,n))
    def j(t,u):
        x,a,y,z=u.reshape(4,n); F=WA@a+WI@y; XA=x[:,None]*WA; XI=x[:,None]*WI
        return np.block([[d(-(P['mu']+P['nu'])-F),-XA,-XI,d(P['de'])],[d(F),XA-d(P['r']),XI,O],[O,d(P['al']),-d(P['rh']),O],[d(P['nu']),d(P['ka']),d(P['ga']),-d(P['e'])]])
    return j
def equil(P,WA,WI,f):
    r,rh,e=P['r'],P['rh'],P['e']; op=P['mu']>0; den=np.where(op,(P['mu']+P['nu'])*e-P['de']*P['nu'],1.)
    G=np.where(op,(e-P['de']*(P['ka']*rh+P['al']*P['ga'])/(r*rh))/den,(r+P['de']+P['de']*P['al']/rh)/(r*(P['de']+P['nu']))); w=WA/r+WI*P['al']/(r*rh)
    for k in range(20000):
        g=w@(P['x0']*f/(1+G*f)); 
        if abs(g-f).max()<=1e-15*f.max() or f.max()<1e-200: break
        f=g
    J=P['x0']*f/(1+G*f); a=J/r; y=P['al']*a/rh; x=P['x0']-G*J; return np.concatenate([x,a,y,(P['mu']*P['p']+P['ka']*a+P['ga']*y+P['nu']*x)/e]),f
def run(P,WA,WI,f,j,u,T,n):
    """LSODA; if it stalls or fails, once more with ln a, ln y (deep troughs); None if both fail"""
    global fb
    k=[0]; cap=[40000]
    def lim(g):
        def h(t,w):
            k[0]+=1
            if k[0]>cap[0]: raise TimeoutError
            return g(t,w)
        return h
    for m in(0,1):
        k[0]=0
        try:
            if m==0: so=solve_ivp(lim(f),(0,T),u,method='LSODA',jac=j,rtol=1e-8,atol=np.repeat([1e-13,1e-50,1e-50,1e-13],n)); Y=so.y
            else:
                fb+=1; w=u.copy(); w[n:3*n]=np.log(np.maximum(w[n:3*n],1e-60))
                def g(t,w):
                    v=w.copy(); v[n:3*n]=np.exp(np.minimum(w[n:3*n],50)); d=f(t,v); d[n:3*n]/=np.maximum(v[n:3*n],1e-300); return d
                so=solve_ivp(lim(g),(0,T),w,method='LSODA',rtol=1e-8,atol=1e-11); Y=so.y.copy(); Y[n:3*n]=np.exp(Y[n:3*n])
            if so.success and np.isfinite(Y).all() and Y.min()>-1e-9: return Y
        except (TimeoutError,ValueError): pass
    return None
fb=und=0; R={}; t0=time.time(); worst=0; mn=9; ctl=0
for it in range(N):
    if time.time()-t0>85: print('time limit after',it,'networks'); break
    n=int(rng.integers(1,5))
    if part=='th': kinds=list(rng.choice(['A','B','C','D','D','closed'],n))
    elif part=='un' or part=='st': kinds=list(rng.choice(['cond','cond','closed'],n))
    elif part=='open': kinds=['open']+list(rng.choice(['open','D','closed'],n-1))
    else: kinds=list(rng.choice(['any','any','closed'],n))
    P,WA,WI=build(kinds); tg=float(rng.choice([.5,.95,1.05,1.5,4,15])) if part=='th' else float(rng.choice([.5,.95])) if part=='un' else float(rng.choice([1.05,1.5,4,15])) if part=='open' else float(rng.choice([.5,1.,3.])) if part=='st' else float(rng.choice([.5,.99,1.02,3,30]))
    s=tg/rad(Kmat(P,WA,WI)); WA,WI=WA*s,WI*s; free=np.concatenate([P['x0'],0*P['x0'],0*P['x0'],P['z0']]); f=rhs(P,WA,WI); j=jac(P,WA,WI); clo=P['mu']==0
    assert abs(f(0,free)).max()<1e-9*(1+P['e'].max())
    if part=='eq':
        E=[equil(P,WA,WI,np.exp(rng.normal(0,4,n))) for _ in range(4)]; c=R.setdefault('R0>1' if tg>1 else 'R0<1',[0,0]); c[0]+=1
        if tg>1:
            e=E[0][0]; dif=max(abs(q[0]/e-1).max() for q in E[1:]); w=np.linalg.eigvals(j(0,e)); res=abs(f(0,e)).max()/(1+abs(j(0,e)).max()*e.max())
            k=clo.sum(); w=np.sort(w.real)      # one zero eigenvalue per closed city (size)
            bad=dif>1e-7 or (e<0).any() or (e[:3*n]<=0).any() or (w[-1-k]>=0) or (k>0 and abs(w[-k:]).max()>1e-8*(1+abs(w[0]))) or res>1e-9; worst=max(worst,dif)
        else: bad=max(q[1].max() for q in E)>1e-5
        c[1]+=bad; continue
    slow=min([q for q in np.concatenate([P['mu'],P['de'],P['rh'],P['e'],P['mu']+P['nu'],P['r']]) if q>0])
    if part=='st':
        a=rng.random(n)*(rng.random(n)<.7); y=rng.random(n); z=-rng.random(n)*rng.integers(0,2); x=rng.uniform(-1,1,n); q=[]
        for d in(1e-4,1e-6,1e-8):      # same direction, smaller and smaller; z down to 0, i.e. below the stock vaccinated at birth
            u=np.stack([P['x0']+d*x,d*a,d*y,np.maximum(P['z0']+d*z,0)]); u[0]=np.where(clo,1-u[1]-u[2]-u[3],u[0]); u=u.ravel()
            so=solve_ivp(f,(0,20/slow),u,method='LSODA',jac=j,rtol=1e-8,atol=1e-11*d); q.append(abs(so.y-free[:,None]).max()/abs(u-free).max())
        R.setdefault(tg,[]).append((q[2],q[2]/q[1]))
        continue
    eq=equil(P,WA,WI,np.ones(n))[0] if tg>1 else free
    T=40/slow/min(1,abs(tg-1))*(1 if tg<1 else 1.5); far=0
    for q in range(3):
        u=rng.dirichlet([.4]*4,n).T*np.where(clo,1,np.exp(rng.uniform(-2,2,n)))
        if q: u[0]+=np.where(clo,u[3],0); u[3]=0
        if q==2: u[1]*=1e-6; u[2]*=1e-6; u[0]=np.where(clo,1-u[1]-u[2]-u[3],u[0])
        Y=run(P,WA,WI,f,j,u.ravel(),T,n)
        if Y is None: und+=1; continue
        v=abs(Y[:,-1]-eq).max(); mn=min(mn,Y.min())
        far=max(far,v if v==v else np.inf)
        ctl+=abs(Y[:,-1]-(free if tg>1 else free*1.01)).max()>1e-5
    c=R.setdefault(('R0>1' if tg>1 else 'R0<1')+(' D&p>0' if any(k=='D' and p>0 for k,p in zip(kinds,P['p'])) else ''),[0,0,0.]); c[0]+=1; c[1]+=not far<1e-5; c[2]=max(c[2],far)
    if not far<1e-5: print('  deviates',kinds,tg,far,'T',T,{k:np.round(v,4).tolist() for k,v in P.items()})
if part=='st': print('st seed',sys.argv[1],{t:(len(v),'largest deviation/d at d=1e-8: %.1f'%max(q[0] for q in v),'largest growth of this ratio from d=1e-6 to 1e-8: %.2f'%max(q[1] for q in v)) for t,v in sorted(R.items())})
else: print(part,'seed',sys.argv[1],R,'worst',worst,'smallest number seen %.0e'%mn,'control: starts not near the wrong target',ctl,'| second attempt',fb,'undecided starts',und)
