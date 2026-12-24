"""Reviewer's simulation of Theorem A, written from the model in SATZ.md section 1-2, with edge cases:
one infected city (down to 1e-12) and all others infection-free, cities with x=0 (all immune), empty classes (p=0) that start occupied, equal rates, sparse W.
Control: the same integrator on three stages (152,133,1,1,1), which must not settle."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from multiprocessing import Pool
def run(seed):
    r=np.random.default_rng(seed); n=int(r.integers(1,7)); K=int(r.integers(1,5))
    g=10**r.uniform(-.5,1.7,n); d=10**r.uniform(-1.5,1,(n,K)); p=r.dirichlet(np.full(K,.5),n)
    if K>1 and seed%3==0: p[:,0]=0; p/=p.sum(1,keepdims=True)
    if K>2 and seed%4==0: d[:,1]=d[:,2]
    W=np.roll(np.eye(n),1,0)*10**r.uniform(-3,0,(n,n))+(r.random((n,n))<.3)*10**r.uniform(-3,1,(n,n))
    R0=1+10**r.uniform(-.7,.8); W*=R0/np.abs(np.linalg.eigvals(W/g[:,None])).max()
    T=(p/d).sum(1); y=np.full(n,.1)
    for _ in range(200000):
        F=W@y; q=F/(g+F*(1+g*T))
        if np.abs(q/y-1).max()<1e-14: break
        y=q
    ye=y; ze=g[:,None]*p*ye[:,None]/d; xe=1-(1+g*T)*ye; Fe=W@ye; N=n*(K+1); J=np.zeros((N,N))
    for i in range(n):
        J[i,:n]+=xe[i]*W[i]; J[i,i]-=g[i]+Fe[i]
        for k in range(K): c=n+i*K+k; J[i,c]=-Fe[i]; J[c,c]=-d[i,k]; J[c,i]=g[i]*p[i,k]
    lam=np.linalg.eigvals(J).real.max()
    y0=np.zeros(n); y0[r.integers(n)]=10**r.uniform(-12,-.5); mode=seed%3
    z0=r.dirichlet(np.ones(K),n)*(0 if mode==0 else 1 if mode==1 else r.random((n,1)))*(1-y0)[:,None]
    def f(t,u): y=u[:n]; z=u[n:].reshape(n,K); return np.r_[(1-y-z.sum(1))*(W@y)-g*y,(g[:,None]*p*y[:,None]-d*z).ravel()]
    H=min(200/d.min()+60/max(-lam,1e-6),2e5); t1=1e-3/g.max()
    u0=np.r_[y0,z0.ravel()]; h=t1/200
    for _ in range(200): k1=f(0,u0); k2=f(0,u0+h/2*k1); k3=f(0,u0+h/2*k2); k4=f(0,u0+h*k3); u0=u0+h/6*(k1+2*k2+2*k3+k4)   # short start: cities with y=0 become infected
    assert (u0[:n]>0).all()
    def fl(t,v): y=np.exp(v[:n]); z=v[n:].reshape(n,K); return np.r_[(1-y-z.sum(1))*(W*np.exp(np.clip(v[:n]-v[:n,None],None,600))).sum(1)-g,(g[:,None]*p*y[:,None]-d*z).ravel()]   # ln y, ratios y_j/y_i: no underflow however small y gets
    s=solve_ivp(fl,(t1,H),np.r_[np.log(u0[:n]),u0[n:]],method='LSODA',rtol=1e-8,atol=1e-11,t_eval=[H]); q=np.exp(s.y[:n,-1]) if s.success else np.full(n,np.nan)
    return seed,n,lam,abs(q/ye-1).max(),q.min(),(s.y[:n].min() if s.success else 0)
def control():
    f=lambda t,u:[152*(1-sum(u))*u[0]-133*u[0],133*u[0]-u[1],u[1]-u[2],u[2]-u[3]]
    y=1/3200; s=solve_ivp(f,(0,6000),[y*1.5,133*y,133*y,133*y],method='LSODA',rtol=1e-9,atol=1e-30,t_eval=np.linspace(5900,6000,20000)); return s.y[0].max()/s.y[0].min()
if __name__=='__main__':
    c=int(sys.argv[1])
    with Pool(4) as q: a=q.apply_async(control); R=q.map(run,range(int(sys.argv[2]) if len(sys.argv)>2 else 0,c+(int(sys.argv[2]) if len(sys.argv)>2 else 0)),chunksize=4); a=a.get()
    bad=[x for x in R if not x[3]<1e-4]
    print('mixtures: %d networks with 1-6 cities, not settled: %d, largest eigenvalue real part %.2e, largest relative distance %.1e'%(c,len(bad),max(x[2] for x in R),max(x[3] for x in R)))
    for x in bad[:10]: print('  ',x)
    print('control, three stages: y max/min at the end = %.3f (must stay well above 1)'%a)
