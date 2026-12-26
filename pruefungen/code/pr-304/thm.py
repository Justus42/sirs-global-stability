# Theorem 1: adversarial search for a counterexample.  Networks 1-4 cities, piecewise constant contacts and rates,
# contacts may vanish for part of the period (holidays, all cities at once), different g_k,w_k per city and time, g=q w.
# A) contraction factor: largest multiplier of the periodic wave (hill climbing).  B) two starts meet.
import numpy as np, sys
from numba import njit
from multiprocessing import Pool
@njit(cache=True)
def rk(X,B,G,W,d,Ns):
    S,n=G.shape; m=X.shape[0]
    def f(X,k):
        Y=np.zeros_like(X)
        for a in range(m):
            for c in range(n):
                F=0.
                for l in range(n): F+=B[k,c,l]*X[a,0,l]
                Y[a,0,c]=F*(1-X[a,0,c]-X[a,1,c])-G[k,c]*X[a,0,c]; Y[a,1,c]=G[k,c]*X[a,0,c]-W[k,c]*X[a,1,c]
        return Y
    for k in range(S):
        h=d[k]/Ns[k]
        for _ in range(Ns[k]):
            a=f(X,k);b=f(X+h/2*a,k);c=f(X+h/2*b,k);X=X+h/6*(a+2*b+2*c+f(X+h*c,k))
    return X
def build(y,n,S,q,hol):
    y=np.clip(y,-6,6); a=0
    d=np.exp(np.clip(y[:S],-4,1.5)); a=S
    W=np.exp(y[a:a+S*n].reshape(S,n)*.6); a+=S*n
    G=W*q*np.exp(-np.abs(y[a:a+S*n].reshape(S,n))*.3*(q<=2)); a+=S*n
    B=np.exp(1.2*y[a:a+S*n*n].reshape(S,n,n))*q/n
    if hol: B[-1]=0.                      # nobody meets anybody in the last segment
    return B,G,W,d
def wave(y,n,S,q,hol,meet=False,seed=0):
    B,G,W,d=build(y,n,S,q,hol)
    M=np.eye(n)
    from scipy.linalg import expm
    for k in range(S): M=expm(d[k]*(B[k]-np.diag(G[k])))@M
    if not np.isfinite(M).all() or max(abs(np.linalg.eigvals(M)))<1.05: return 0.
    Ns=np.array([int(d[k]*(B[k].sum(1).max()+G[k].max()+W[k].max())*1.0)+8 for k in range(S)])
    if (Ns*1).sum()>12000: return 0.
    if meet:
        g=np.random.default_rng(seed); X=np.empty((2,2,n)); X[:,0]=np.exp(g.uniform(-12,-.7,(2,n))); X[:,1]=g.uniform(0,.45,(2,n))
        for p in range(1500):
            X=rk(X,B,G,W,d,Ns)
            if p>5 and np.abs(np.log(X[0,0]/X[1,0])).max()<1e-8 : return 1.
        return -np.abs(np.log(X[0,0]/X[1,0])).max()
    X=np.full((1,2,n),.2)
    for p in range(200):
        Z=rk(X,B,G,W,d,Ns)
        dd=np.abs(Z-X).max(); X=Z
        if dd<1e-11: break
    e=1e-6; V=np.repeat(X,4*n,0); v=np.empty((2*n,2*n))
    for c in range(2*n):
        k,l=divmod(c,n); st=e*(X[0,0,l] if k==0 else 1); V[2*c,k,l]+=st; V[2*c+1,k,l]-=st
    if dd>1e-7: return 0. if q<=2 else 2.
    Z=rk(V,B,G,W,d,Ns)
    for c in range(2*n):
        k,l=divmod(c,n); st=e*(X[0,0,l] if k==0 else 1); v[:,c]=((Z[2*c]-Z[2*c+1])/(2*st)).ravel()
    m=np.linalg.eigvals(v); per=d.sum()
    # sup-norm type rate per unit time is trivial for T->0, so report multiplier after total time 3/min w
    return max(abs(m))**(max(1,3/(per)))
def job(a):
    kind,n,S,q,hol,seed=a; g=np.random.default_rng(seed); N=S+2*S*n+S*n*n
    if kind=="meet":
        r=[wave(g.normal(size=N),n,S,q,hol,True,seed*100+k) for k in range(60)]
        return a,sum(x==1 for x in r),sum(x==0 for x in r),[x for x in r if x<0]
    best=0;y=g.normal(size=N)
    for it in range(700):
        z=(y+g.normal(size=N)*g.choice([.05,.2,.6])) if best>0 else g.normal(size=N)
        m=wave(z,n,S,q,hol)
        if m>best and np.isfinite(m): best,y=m,z
    return a,best
if __name__=="__main__":
    J=[("meet",1,4,20.,0,9),("mult",1,4,20.,0,5),("mult",2,4,20.,0,6)]+[("mult",n,4,2.,h,s) for n in (1,2,3) for h in (0,1) for s in (7,)]+[("meet",n,4,2.,h,s) for n in (1,2,4) for h in (0,1) for s in (1,2)]
    with Pool(4) as p:
        for x in p.imap(job,J,chunksize=1): print(*x,flush=True)
