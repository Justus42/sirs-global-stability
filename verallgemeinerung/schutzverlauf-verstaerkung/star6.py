import numpy as np, sys
from scipy.optimize import minimize
from multiprocessing import Pool
from star import exp_,gam,mix,mul,ph_from_f
import star2
CASES=dict(star2.CASES)
CASES['gamma 2.5 (must fail)']=ph_from_f(gam(2.5,1)); CASES['gamma 4 (must fail)']=ph_from_f(gam(4,1))
CASES['I=.05 + gamma 1.5 (must fail)']=ph_from_f(mul(exp_(.05),gam(1.5,.95)))
def solve(args):
    name,seed,N,FM=args
    ph=CASES[name]; r=np.random.default_rng(seed); T=float(np.real(ph(np.array([1e-9+0j]))[0]))
    L=T*np.exp(r.uniform(np.log(.2),np.log(8))); LF=np.log(FM/T)
    n=np.fft.fftfreq(N,1/N); z=np.where(n==0,1e-9,2j*np.pi*n/L)
    col=np.real(np.fft.ifft(ph(z)*(abs(n)<N/2))); C=col[(np.arange(N)[:,None]-np.arange(N)[None,:])%N]
    x=np.arange(N)/N; I=np.eye(N); K=N//10; k=np.arange(1,K+1)
    B=np.hstack([np.ones((N,1)),np.cos(2*np.pi*np.outer(x,k)),np.sin(2*np.pi*np.outer(x,k))])
    def lf(c):                       # smooth cap  LF - softplus
        y=LF-B@c; e=np.exp(-np.clip(y,-40,40)); return LF-np.logaddexp(0,y), 1/(1+e)
    def f(c):
        l,dl=lf(c); F=np.exp(np.clip(l,-40,20)); M=I+C*F; S=np.linalg.solve(M,np.ones(N))
        if S.min()<=1e-7 or S.max()>1.0001: return 1e3,0*c
        m=(S*F).mean(); v=np.log(F.mean())+np.log(S).mean()-np.log(m)
        a=np.linalg.solve(M.T,1/(N*S)-F/(N*m)); dF=1/(N*F.mean())-S/(N*m)-S*(C.T@a)
        D=np.log(S.mean())-np.log(S).mean()+1e-7; b=np.linalg.solve(M.T,1/(N*S.mean())-1/(N*S)); dD=-S*(C.T@b); q=v/D
        return q,B.T@((dF-q*dD)/D*F*dl)
    c0=np.zeros(B.shape[1]); c0[0]=r.uniform(-1,LF); j=r.integers(1,5); s=r.choice([.1,1.5]); c0[1:1+j]=r.normal(0,s,j); c0[1+K:1+K+j]=r.normal(0,s,j)
    o=minimize(f,c0,jac=True,method='L-BFGS-B',options=dict(maxiter=300))
    def fine(N2):                 # same function F, finer grid: only this value counts
        n=np.fft.fftfreq(N2,1/N2); z=np.where(n==0,1e-9,2j*np.pi*n/L); col=np.real(np.fft.ifft(ph(z)*(abs(n)<N2/2)))
        C=col[(np.arange(N2)[:,None]-np.arange(N2)[None,:])%N2]; x=np.arange(N2)/N2
        y=LF-(o.x[0]+np.cos(2*np.pi*np.outer(x,k))@o.x[1:1+K]+np.sin(2*np.pi*np.outer(x,k))@o.x[1+K:]); F=np.exp(LF-np.logaddexp(0,y))
        S=np.linalg.solve(np.eye(N2)+C*F,np.ones(N2))
        if S.min()<=0: return 9,S
        return (np.log(F.mean())+np.log(S).mean()-np.log((S*F).mean()))/(np.log(S.mean())-np.log(S).mean()+1e-7),S
    q2,_=fine(4*N) if o.fun<.3 else (o.fun,0); q3,S=fine(8*N) if q2<.02 else (q2,None)
    if S is None: S=fine(2*N)[1]
    return name,q3,L/T,S.min(),S.max(),1/np.exp(np.log(np.maximum(S,1e-300)).mean())
if __name__=='__main__':
    N,K,FM=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3])
    with Pool(4) as p: R=p.map(solve,[(n,s,N,FM) for n in CASES for s in range(K)],chunksize=2)
    for n in CASES:
        q=sorted([r for r in R if r[0]==n],key=lambda r:r[1]); print(f'{n:34s}',*[f'{r[1]:+.4f} (L={r[2]:.2f} S {r[3]:.2g}..{r[4]:.2g} R0~{r[5]:.0f})' for r in q[:3]],'neg:',sum(r[1]<-1e-6 for r in q))
