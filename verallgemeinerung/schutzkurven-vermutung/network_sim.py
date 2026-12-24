"""Direct simulation of random networks. Each city: several parallel immune classes, each with one or two stages (always Re P^ >= 0). Large disturbances.
Usage: network_sim.py mode count [low] ; mode 'mix' (one stage per class), 'two' (one or two stages), 'control' (single chain of three stages, long immunity: known to oscillate).
Optional third argument 'low': y(0) between 1e-14 and 1e-4 in every city, integrated in ln y."""
import sys,numpy as np
from scipy.integrate import solve_ivp
from multiprocessing import Pool
def one(a):
    seed,mode,low=a; rng=np.random.default_rng(seed); n=int(rng.integers(1,8)) if mode!='control' else int(rng.integers(1,4))
    for _ in range(1000):
        g=np.exp(rng.uniform(-1,5,n)); topo=rng.choice(['full','ring','cycle'])
        if mode=='control': g=np.full(n,200.)*np.exp(rng.uniform(-.1,.1,n))
        W=np.exp(rng.uniform(-3,2,(n,n)))*(rng.random((n,n))<.6)
        if topo=='cycle': W=np.exp(rng.uniform(-3,3,(n,n)))*np.roll(np.eye(n),1,0)
        elif topo=='ring': W=W*(np.eye(n)>0)
        W=W+np.exp(rng.uniform(-3,1,(n,n)))*np.roll(np.eye(n),1,0)
        R=np.abs(np.linalg.eigvals(W/g[:,None])).max(); R0=1+np.exp(rng.uniform(-2.5,1.5)) if mode!='control' else rng.uniform(1.05,1.18)
        W*=R0/R; break
    cls=[]
    for i in range(n):
        if mode=='control': cls.append([(1.,[1.,1.,1.])]); continue
        m=int(rng.integers(1,5)); p=rng.dirichlet(np.full(m,.7)); cls.append([(p[c],list(np.exp(rng.uniform(-5,2,1 if mode=='mix' or rng.random()<.35 else 2)))) for c in range(m)])
    # state: y (n), then stages
    idx=[]; q=n
    for i in range(n):
        for p,d in cls[i]:
            idx.append((i,p,d,q)); q+=len(d)
    own=np.zeros(q,int); src=np.zeros((q,q)); 
    for i in range(n): src[i,i]=-g[i]; own[i]=i
    A=np.zeros((q,q)); A[range(n),range(n)]=-g
    for i,p,d,s in idx:
        for j,dj in enumerate(d):
            own[s+j]=i; A[s+j,s+j]=-dj; A[s+j,(i if j==0 else s+j-1)]=(g[i]*p if j==0 else d[j-1])
    S=(own[None]==np.arange(n)[:,None])*1.
    def f(t,u): y=np.maximum(u[:n],0); r=A@u; r[:n]+=(1-S@u)*(W@y); return r
    def jac(t,u):
        J=A.copy(); y=u[:n]; J[:n]-=S*(W@y)[:,None]; J[:n,:n]+=(1-S@u)[:,None]*W; return J
    # equilibrium
    T=np.array([sum(p*sum(1/x for x in d) for p,d in cls[i]) for i in range(n)]); y=np.full(n,.1)
    for _ in range(100000):
        F=W@y; z=F/(g+F*(1+g*T)); 
        if np.abs(z-y).max()<1e-15: break
        y=z
    eq=np.zeros(q); eq[:n]=y
    for i,p,d,s in idx:
        for j,dj in enumerate(d): eq[s+j]=g[i]*p*y[i]/dj
    u=rng.dirichlet(np.full(q,.5))*0; 
    for i in range(n):
        k=np.where(own==i)[0]; sh=rng.dirichlet(np.full(len(k)+1,.4)); u[k]=sh[1:]
    u[:n]=np.maximum(u[:n],1e-4)*.999 if not low else 10**rng.uniform(-14,-4,n)
    lam=np.linalg.eigvals(jac(0,eq)).real.max(); t=0; H=40/max(-lam,1e-3) if mode!='control' else 600.; H=min(H,20000)
    if low and mode!='control': H+=40/np.linalg.eigvals(W-np.diag(g)).real.max()+10/min(min(d) for c in cls for p,d in c)   # time to grow from 1e-14 and to lose the initial immunity
    if low:   # state (ln y, stages)
        def parts(v): y=np.exp(v[:n]); E=np.exp(np.minimum(v[:n][None]-v[:n][:,None],600)); return np.r_[y,v[n:]],W*E
        def fl(t,v): w,WE=parts(v); r=A@w; r[:n]=(1-S@w)*WE.sum(1)-g; return r
        def jl(t,v):
            w,WE=parts(v); J=A.copy(); J[:,:n]*=w[:n]; q=WE.sum(1); x=1-S@w; D=S.copy(); D[:,:n]*=w[:n]
            J[:n]=-D*q[:,None]; J[:n,:n]+=x[:,None]*(WE-np.diag(q)); return J
        s=solve_ivp(fl,(0,H),np.r_[np.log(u[:n]),u[n:]],method='LSODA',jac=jl,rtol=1e-8,atol=1e-11,t_eval=np.linspace(.9*H,H,400)); Y=np.exp(s.y[:n])
    else:
        s=solve_ivp(f,(0,H),u,method='LSODA',jac=jac,rtol=1e-8,atol=1e-13,t_eval=np.linspace(.9*H,H,400)); Y=s.y[:n]
    amp=((Y.max(1)-Y.min(1))/y).max(); dist=np.abs(Y[:,-1]/y-1).max()
    return seed,n,q,R0,lam,H,amp,dist,s.success
if __name__=='__main__':
    mode,c=sys.argv[1],int(sys.argv[2]); low='low' in sys.argv[3:]
    with Pool(4) as p: R=p.map(one,[(s,mode,low) for s in range(c)],chunksize=2)
    bad=[r for r in R if not r[7]<=1e-3 or not r[8]]; print(mode,'low start' if low else '','networks',c,'cities 1-%d'%max(r[1] for r in R),'not settled (deviation > 1e-3 at the end):',len(bad),'| largest eigenvalue real part %.2e'%max(r[4] for r in R),'| solver failures',sum(not r[8] for r in R))
    for r in bad[:6]: print('   seed %d n %d states %d R0 %.3f leading eig %.2e horizon %.0f relative swing %.2e distance %.2e ok %s'%r)
