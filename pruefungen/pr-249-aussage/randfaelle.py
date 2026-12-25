# usage: python randfaelle.py A   (or B, C, D, E, F)
import sys, os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[v]='1'
import numpy as np
from scipy.integrate import solve_ivp
rng=np.random.default_rng([20261225,ord(sys.argv[1])])
def net(n):
    W=np.zeros((n,n))
    for i in range(n): W[i,(i+1)%n]=10**rng.uniform(-1,1)      # ring: irreducible
    W+= (rng.random((n,n))<0.4)*10**rng.uniform(-1.5,1,(n,n))
    return W
def rates(n): 
    g=10**rng.uniform(-.5,1,n); e=10**rng.uniform(-2,1,n)*(rng.random(n)<.75)
    return g,e,10**rng.uniform(-2,1,n),10**rng.uniform(-2,1,n)
def rhs(W,g,e,c,d):
    n=len(g)
    def f(t,s):
        y,a,b=s[:n],s[n:2*n],s[2*n:]
        return np.concatenate([(1-y-a-b)*(W@y)-g*y, g*y-(c+e)*a, c*a-d*b])
    return f
def R0(W,g): return max(abs(np.linalg.eigvals(W/g)))
def eq(W,g,e,c,d):
    with np.errstate(divide='ignore',invalid='ignore'):
        T=1/(c+e)+c/((c+e)*d)
    f=W@np.ones(len(g))
    for _ in range(20000):
        fn=W@(f/(g+f*(1+g*T)))
        if np.max(abs(fn-f))<1e-15: break
        f=fn
    y=f/(g+f*(1+g*T)); a=g*y/(c+e); return np.concatenate([y,a,c*a/d])
def jac(W,g,e,c,d,s):
    n=len(g); y,a,b=s[:n],s[n:2*n],s[2*n:]; F=np.diag(W@y); x=np.diag(1-y-a-b); D=np.diag; O=np.zeros((n,n))
    return np.block([[x@W-F-D(g),-F,-F],[D(g),-D(c+e),O],[O,D(c),-D(d)]])
def start(n):
    p=rng.dirichlet(np.ones(4)*.4,n); y=p[:,1].copy()
    k=rng.random(n)<.5; k[rng.integers(n)]=False; y[k]=0
    if rng.random()<.3: y*=1e-9
    a=p[:,2]
    b=p[:,3] if rng.random()<.5 else 1-y-a      # x(0)=0 everywhere
    return np.concatenate([y,a,np.maximum(b,0)])
def run(W,p,s0,target,T):
    s=solve_ivp(rhs(W,*p),(0,T),s0,method='LSODA',t_eval=np.linspace(0,T,400),rtol=1e-9,atol=1e-30); return np.max(abs(s.y[:,-1]-target)), s.y
part=sys.argv[1]
if part=='A':
    # A: equilibria, R0>1
    worst=-9; m=0; res=0
    while m<3000:
        n=rng.integers(1,6); W=net(n); p=rates(n); r=R0(W,p[0])
        if r<1.02: continue
        s=eq(W,*p); res=max(res,np.max(abs(rhs(W,*p)(0,s))))
        worst=max(worst,np.linalg.eigvals(jac(W,*p,s)).real.max()); m+=1
    print('A: 3000 equilibria, R0>1, largest real part',worst,'largest residual',res)
if part in 'BC':
    for name,lo,hi in [('B: R0>1',1.05,20) if sys.argv[1]=='B' else ('C: R0<=1',.2,.97)]:
        dist=[];neg=0
        for _ in range(150):
            n=rng.integers(1,6); W=net(n); p=rates(n); W*=rng.uniform(lo,min(hi,4))/R0(W,p[0])
            t=eq(W,*p) if lo>1 else np.zeros(3*n)
            mu=-np.linalg.eigvals(jac(W,*p,t)).real.max()
            dd,Y=run(W,p,start(n),t,60/mu+2000); dist.append(dd); neg=min(neg,Y.min(),(1-Y[:n]-Y[n:2*n]-Y[2*n:]).min())
        print(name,': 150 runs, largest final distance',max(dist),'most negative fraction',neg)
if part=='D':
    # D: exactly R0=1, slow
    dist=[]
    for _ in range(30):
        n=rng.integers(1,4); W=net(n); p=rates(n); W/=R0(W,p[0]); dist.append([run(W,p,start(n),0,T)[0] for T in (1e3,1e5)])
    print('D: R0=1, largest distance at t=1e3, 1e5',np.max(dist,0))
if part=='E':
    # E: delta1=0 with eps>0 in some cities (excluded by the statement); F: delta2=0 in one city (excluded)
    dist=[]
    for _ in range(60):
        n=rng.integers(1,5); W=net(n); p=list(rates(n)); p[1]=np.maximum(p[1],.05); k=rng.random(n)<.6; k[0]=True; p[2]=np.where(k,0,p[2])
        W*=rng.uniform(1.1,4)/R0(W,p[0]); t=eq(W,*p); mu=-np.linalg.eigvals(jac(W,*p,t)).real.max()
        dist.append(run(W,p,start(n),t,60/mu+2000)[0])
    print('E: delta1=0 in some cities, eps>0: largest final distance to equilibrium',max(dist))
if part=='F':
    ys=[]
    for _ in range(30):
        n=rng.integers(1,5); W=net(n); p=list(rates(n)); p[3][0]=0; W*=rng.uniform(1.5,4)/R0(W,p[0])
        s=solve_ivp(rhs(W,*p),(0,1e6),start(n),method='LSODA',rtol=1e-9,atol=1e-14); ys.append(s.y[0,-1])
    print('F: delta2=0 in city 0, R0>1: largest y_0 at t=1e6',max(ys))
