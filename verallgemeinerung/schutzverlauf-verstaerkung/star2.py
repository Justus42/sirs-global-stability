"""Same search on a backward-Euler lattice: z -> (1-exp(-i th))/h. Lattice versions of the proven cases still obey (*) exactly, so a
negative value is not a discretisation artefact of the scheme (but may vanish for h->0; refine)."""
import numpy as np, sys
from scipy.optimize import minimize
from multiprocessing import Pool
from star import exp_,gam,mix,mul,ph_from_f
def fam():
    C={}
    C['SIRS I=.1 (proven)']=ph_from_f(mul(exp_(.1),exp_(.9)))
    C['gamma 2 (proven)']=ph_from_f(gam(2,1))
    C['gamma 3 (must fail)']=ph_from_f(gam(3,1))
    for I,p,a in ((.02,.9,.1),(.1,.7,.1),(.1,.5,.1),(.02,.5,.3),(.005,.95,.05),(.3,.9,.02)):
        b=(1-p*a)/(1-p); C[f'I={I} D: {p}@{a} {1-p:.2f}@{b:.2f}']=ph_from_f(mul(exp_(I),mix([p,1-p],[a,b])))
    f=mul(exp_(.1),exp_(.9))
    for mu,q in ((.02,.1),(.02,.5),(.002,.1),(.1,.9)): C[f'SIRS I=.1 mu={mu} death={q}']=(lambda mu,q:lambda z:(1-(1-q)*f(z+mu))/(z+mu))(mu,q)
    for m in (.3,.5,.8): C[f'I=.02 D=gamma {m}']=ph_from_f(mul(exp_(.02),gam(m,.98)))
    return C
CASES=fam()
def solve(a):
    name,seed,N,mode=a; ph=CASES[name]; r=np.random.default_rng(seed)
    T=float(np.real(ph(np.array([1e-9+0j]))[0])); L=T*np.exp(r.uniform(np.log(.1),np.log(8))); h=L/N
    th=2*np.pi*np.fft.fftfreq(N); z=(1-np.exp(-1j*th))/h; z=np.where(th==0,1e-9,z)
    col=np.real(np.fft.ifft(ph(z))); C=col[(np.arange(N)[:,None]-np.arange(N)[None,:])%N]; I=np.eye(N)
    def f(u):
        F=np.exp(np.clip(u,-30,14)); M=I+C*F; S=np.linalg.solve(M,np.ones(N)); S=np.maximum(S,1e-14)
        m=(S*F).mean(); v=np.log(F.mean())+np.log(S).mean()-np.log(m)
        a=np.linalg.solve(M.T,1/(N*S)-F/(N*m)); dF=1/(N*F.mean())-S/(N*m)-S*(C.T@a)
        D=np.log(S.mean())-np.log(S).mean()+1e-6
        b=np.linalg.solve(M.T,1/(N*S.mean())-1/(N*S)); dD=-S*(C.T@b); q=v/D
        return q,(dF-q*dD)/D*F
    x=np.arange(N)/N; u=np.full(N,r.uniform(-1,5))
    for k in range(1,r.integers(2,6)): u=u+r.normal(0,2.)*np.cos(2*np.pi*k*(x-r.uniform()))
    o=minimize(f,u,jac=True,method='L-BFGS-B',options=dict(maxiter=250))
    F=np.exp(np.clip(o.x,-30,14)); S=np.linalg.solve(I+C*F,np.ones(N)); return name,o.fun,L/T,S.min(),S.max(),1/np.exp(np.log(S).mean())
if __name__=='__main__':
    N=int(sys.argv[1]);K=int(sys.argv[2])
    with Pool(4) as p: R=p.map(solve,[(n,s,N,0) for n in CASES for s in range(K)],chunksize=2)
    for n in CASES:
        q=sorted([r for r in R if r[0]==n],key=lambda r:r[1]); print(f'{n:36s}',*[f'{r[1]:+.4f} (L={r[2]:.2f} S {r[3]:.1g}..{r[4]:.2g} R0~{r[5]:.0f})' for r in q[:3]])
