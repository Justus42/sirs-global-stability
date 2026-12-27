"""Random search for violations of (*) with S=1-P*J (floating point; usage: mixsearch.py STARTS FMAX). zeta=I+D, I~Exp(c), D mixture of exponentials (with atom 0 and dead/lifelong share via defect).
Time unit 1/c. Period log-uniform. F=exp(band-limited). Value counted only on a 4x finer grid.
Printed value: (ln<F> + <ln S> - ln<J>)/(ln<S> - <ln S>); negative = violation of (*). gam15 is the control that must show violations."""
import numpy as np, sys, os
from scipy.optimize import minimize
from multiprocessing import Pool
def fam(r,kind):
    c=1.
    if kind=='gam15': return (lambda z:(1-(1/(1+z))*(1+z*19/1.5)**-1.5)/z),'I=1 D gamma1.5 mean19 (must fail)'
    if kind=='sirs': 
        d=np.exp(r.uniform(-6,3)); return (lambda z:(1-1/(1+z)/(1+z/d))/z),f'sirs d={d:.3g}'
    n=r.integers(2,4); w=r.dirichlet(np.full(n,.5)); g=np.exp(r.uniform(-7,4,n))
    if r.random()<.2: g[0]=1e6
    mu=np.exp(r.uniform(-8,0)) if kind=='death' else 0.
    q=r.uniform(0,1) if kind=='death' else 0.       # share of deaths
    if kind=='death' and r.random()<.5: n=1;w=np.array([1.]);g=g[1:2]
    f=lambda z:(1-q)*sum(a/(1+z/b) for a,b in zip(w,g))/(1+z)
    return (lambda z:(1-f(z+mu))/(z+mu)),f'{kind} mu={mu:.3g} q={q:.2f} w={np.round(w,3)} g={np.array2string(g,precision=3)}'
def solve(a):
    kind,seed,N,FM=a; r=np.random.default_rng(seed); ph,desc=fam(r,kind)
    T=float(np.real(ph(np.array([1e-10+0j]))[0])); 
    L=np.exp(r.uniform(np.log(.05),np.log(max(20,5*min(T,1e3))))); LF=np.log(FM)
    def ker(N):
        n=np.fft.fftfreq(N,1/N); z=np.where(n==0,1e-10,2j*np.pi*n/L); col=np.real(np.fft.ifft(ph(z)*(abs(n)<N/2)))
        return col[(np.arange(N)[:,None]-np.arange(N)[None,:])%N]
    C=ker(N); x=np.arange(N)/N; I=np.eye(N); K=N//10; k=np.arange(1,K+1)
    B=np.hstack([np.ones((N,1)),np.cos(2*np.pi*np.outer(x,k)),np.sin(2*np.pi*np.outer(x,k))])
    def f(p):
        y=LF-B@p; l=LF-np.logaddexp(0,y); dl=1/(1+np.exp(-np.clip(y,-40,40))); F=np.exp(np.clip(l,-40,20)); M=I+C*F; S=np.linalg.solve(M,np.ones(N))
        if S.min()<=1e-9 or S.max()>1.0001: return 1e3,0*p
        m=(S*F).mean(); v=np.log(F.mean())+np.log(S).mean()-np.log(m)
        a=np.linalg.solve(M.T,1/(N*S)-F/(N*m)); dF=1/(N*F.mean())-S/(N*m)-S*(C.T@a)
        D=np.log(S.mean())-np.log(S).mean()+1e-7; b=np.linalg.solve(M.T,1/(N*S.mean())-1/(N*S)); dD=-S*(C.T@b); q=v/D
        return q,B.T@((dF-q*dD)/D*F*dl)
    p0=np.zeros(B.shape[1]); p0[0]=r.uniform(-np.log(min(T,1e3))-1,LF); j=r.integers(1,5); s=r.choice([.1,1.5]); p0[1:1+j]=r.normal(0,s,j); p0[1+K:1+K+j]=r.normal(0,s,j)
    o=minimize(f,p0,jac=True,method='L-BFGS-B',options=dict(maxiter=200)); q=o.fun; S=None
    N2=4*N; C2=ker(N2); x=np.arange(N2)/N2
    y=LF-(o.x[0]+np.cos(2*np.pi*np.outer(x,k))@o.x[1:1+K]+np.sin(2*np.pi*np.outer(x,k))@o.x[1+K:]); F=np.exp(LF-np.logaddexp(0,y))
    S=np.linalg.solve(np.eye(N2)+C2*F,np.ones(N2))
    q=9. if S.min()<=0 else (np.log(F.mean())+np.log(S).mean()-np.log((S*F).mean()))/(np.log(S.mean())-np.log(S).mean()+1e-7)
    return kind,q,L,T,S.min(),S.max(),desc,seed,o.x
if __name__=='__main__':
    n=int(sys.argv[1]); FM=float(sys.argv[2])
    with Pool(os.cpu_count()) as p: R=p.map(solve,[(k,s,80,FM) for k in ('gam15','sirs','mix','death') for s in range(n)],chunksize=4)
    for k in ('gam15','sirs','mix','death'):
        q=sorted([r for r in R if r[0]==k],key=lambda r:r[1]); print(k,'violations:',sum(r[1]<-1e-6 for r in q),'of',len(q),' runs without valid S:',sum(r[1]==9 for r in q))
        print('  smallest value where S varies by more than 1 percent:')
        for r in [r for r in q if r[5]-r[4]>1e-2*r[5]][:3]: print('   %+.4f period=%.3g T=%.3g S %.2g..%.2g '%r[1:6],r[6])
        for r in [r for r in q if r[1]<-1e-6][:3]: print('   violation %+.4f period=%.3g T=%.3g S %.6g..%.6g '%r[1:6],r[6])
