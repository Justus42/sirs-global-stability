"""Hill climb for an unstable equilibrium with few cities: SIRS, infection only inside a city, people move.
Usage: movement_search.py N ring|gen SEED (45 seconds). ring: beta_i, delta, one movement rate around a ring.
gen: beta_i, gamma_i, one delta, any movement matrix. Only a search, no proof."""
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, sys, time
def FA(X,b,g,d,P):
    n=len(b); x,z=X[:n],X[n:]; y=1-x-z
    A=np.block([[np.diag(-b*y+b*x)+P, np.diag(b*x+d)],[-np.diag(g), -np.diag(g+d)+P]])
    return np.r_[-b*x*y+d*z+P@x, g*y-d*z+P@z],A
def eq(b,g,d,P):
    n=len(b); r=max((b/g).mean(),1.05)
    y=(1-1/r)*d.mean()/(d.mean()+g.mean()); X=np.r_[np.full(n,1/r),np.full(n,1-1/r-y)]
    # relax by implicit Euler (follows the flow), then Newton
    h=.5
    for k in range(60):
        F,A=FA(X,b,g,d,P); X=X+np.linalg.solve(np.eye(2*n)/h-A,F); h*=1.5
        if abs(F).max()<1e-13: break
    y=1-X[:n]-X[n:]
    return X,(y.min()>1e-7 and X.min()>0 and abs(F).max()<1e-11)
def score(p,n,kind):
    b=np.exp(p[:n]); g=np.ones(n); d=np.full(n,np.exp(p[n]))
    if kind=='ring': P=np.exp(p[n+1])*(np.roll(np.eye(n),1,axis=0)-np.eye(n))
    else:
        M=np.exp(p[n+1:n+1+n*n]).reshape(n,n); np.fill_diagonal(M,0); P=M-np.diag(M.sum(1))
        g=np.exp(np.r_[0,p[n+1+n*n:n+n+n*n]]); 
    if np.linalg.eigvals(np.diag(b-g)+P).real.max()<=1e-3: return -9
    try: X,ok=eq(b,g,d,P)
    except Exception: return -9
    if not ok: return -9
    if (1-X[:n]-X[n:]).max()<1e-5: return -9
    ev=np.linalg.eigvals(FA(X,b,g,d,P)[1]); m=ev[ev.real.argmax()]
    return m.real/abs(m)
n=int(sys.argv[1]); kind=sys.argv[2]; rng=np.random.default_rng(int(sys.argv[3])); t0=time.time(); best=(-9,None)
N=n+2 if kind=='ring' else 2*n+n*n+1
while time.time()-t0<45:
    p=rng.normal(0,1.5,N); p[n]=rng.uniform(-7,-1); p[n+1:]-=rng.uniform(0,4); s=score(p,n,kind); sig=1.
    for k in range(400):
        q=p+rng.normal(0,sig,N)*(rng.random(N)<.5); q=np.clip(q,-9,7); t=score(q,n,kind)
        if t>s: p,s=q,t; sig=min(sig*1.3,2)
        else: sig=max(sig*.95,.02)
        if time.time()-t0>45: break
    if s>best[0]: best=(s,p)
print(n,kind,"max Re/|lam| = %.4f"%best[0]); print(" exp(p)=",np.exp(best[1]).round(5).tolist())
