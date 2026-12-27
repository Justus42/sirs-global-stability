"""Search for violations of (*) : ln<F>+<ln S>-ln<SF> >= 0, S = 1 - P*(SF), periodic, spectral collocation.
phat(z): Laplace transform of P(zeta>t); all times scaled so that phat(0)=T=1 (or as given)."""
import numpy as np, sys
from scipy.optimize import minimize
from multiprocessing import Pool
def ph_from_f(f): return lambda z:(1-f(z))/z
def exp_(m): return lambda z:1/(1+m*z)
def gam(k,m): return lambda z:(1+m*z/k)**(-k)
def mix(ps,ms): return lambda z:sum(p/(1+m*z) for p,m in zip(ps,ms))
def mul(a,b): return lambda z:a(z)*b(z)
def shift(ph,mu): return lambda z:ph(z+mu)
def numP(P,tmax,n=200001):
    t=np.linspace(0,tmax,n); p=P(t); h=t[1]-t[0]; w=np.full(n,h); w[0]=w[-1]=h/2
    def f(z):
        z=np.atleast_1d(z); return np.array([np.sum(w*p*np.exp(-zz*t)) for zz in z])
    return f
CASES={
 'SIRS I=.1 D=.9 (control, proven)':ph_from_f(mul(exp_(.1),exp_(.9))),
 'gamma 2 (control, proven)':ph_from_f(gam(2,1)),
 'gamma 2.5 (control, must fail)':ph_from_f(gam(2.5,1)),
 'gamma 3 (control, must fail)':ph_from_f(gam(3,1)),
 'I=.05 + D mix .5@.3 .5@1.6':ph_from_f(mul(exp_(.05),mix([.5,.5],[.3,1.6]))),
 'I=.02 + D mix .9@.1 .1@8.9':ph_from_f(mul(exp_(.02),mix([.9,.1],[.1,8.9]))),
 'I=.05 + D gamma .5':ph_from_f(mul(exp_(.05),gam(.5,.95))),
 'SIRS I=.1 D=.9 mu=.02 death .1':(lambda f:(lambda z:(1-.9*f(z+.02))/(z+.02)))(mul(exp_(.1),exp_(.9))),
 'SIRS I=.1 D=.9 mu=.02 death .5':(lambda f:(lambda z:(1-.5*f(z+.02))/(z+.02)))(mul(exp_(.1),exp_(.9))),
 'weibull 1.5':numP(lambda t:np.exp(-(.9027*t)**1.5),9),
 'weibull 2':numP(lambda t:np.exp(-(.8862*t)**2),7),
 'linear max(1-t/2,0)':numP(lambda t:np.maximum(1-t/2,0),2),
 'cos*cos extremal':numP(lambda t:np.where(t<1,(1-t)*np.cos(np.pi*t)+np.sin(np.pi*t)/np.pi,0),1),
}
def solve(args):
    name,seed,N=args
    ph=CASES[name]; r=np.random.default_rng(seed); T=float(np.real(np.atleast_1d(ph(np.array([1e-9+0j])))[0]))
    L=T*np.exp(r.uniform(np.log(.3),np.log(8)))
    n=np.fft.fftfreq(N,1/N); z=2j*np.pi*n/L; z=np.where(n==0,1e-9,z)
    col=np.real(np.fft.ifft(ph(z)*np.where(abs(n)==N/2,0,1)))   # circulant kernel
    C=col[(np.arange(N)[:,None]-np.arange(N)[None,:])%N]
    x=np.arange(N)/N; I=np.eye(N)
    k=np.arange(1,N//8+1); B=np.hstack([np.ones((N,1)),np.cos(2*np.pi*np.outer(x,k)),np.sin(2*np.pi*np.outer(x,k))]) # smooth log F
    def f(c):
        lf=np.clip(B@c,-40,12); F=np.exp(lf); M=I+C*F
        try: S=np.linalg.solve(M,np.ones(N))
        except Exception: return 1e3,0*c
        if S.min()<=1e-9 or S.max()>1.0001: return 1e3,0*c
        m=(S*F).mean(); v=np.log(F.mean())+np.log(S).mean()-np.log(m)
        g=1/(N*S)-F/(N*m); a=np.linalg.solve(M.T,g)
        dF=1/(N*F.mean())-S/(N*m)-S*(C.T@a)
        D=np.log(S.mean())-np.log(S).mean()+1e-6
        # maximise violation relative to size of the wave
        dD_S=1/(N*S.mean())-1/(N*S); b=np.linalg.solve(M.T,dD_S); dD=-S*(C.T@b)
        q=v/D; dq=(dF-q*dD)/D
        return q,B.T@(dq*F)
    c0=np.zeros(B.shape[1]); c0[0]=r.uniform(-1,4); j=r.integers(1,7); c0[1:1+j]=r.normal(0,1.5,j); c0[1+len(k):1+len(k)+j]=r.normal(0,1.5,j)
    try: o=minimize(f,c0,jac=True,method='L-BFGS-B',options=dict(maxiter=400))
    except Exception as e: return name,9,L,0,0
    F=np.exp(np.clip(B@o.x,-40,12)); S=np.linalg.solve(I+C*F,np.ones(N))
    return name,o.fun,L/T,S.min(),S.max()
if __name__=='__main__':
    import os; os.environ['OMP_NUM_THREADS']='1'
    N=int(sys.argv[1]); K=int(sys.argv[2]); sel=sys.argv[3] if len(sys.argv)>3 else ''
    jobs=[(n,s,N) for n in CASES if sel in n for s in range(K)]
    with Pool(4) as p: R=p.map(solve,jobs,chunksize=2)
    for n in CASES:
        q=sorted([r for r in R if r[0]==n],key=lambda r:r[1])
        if q: print(f'{n:36s} min ratio {q[0][1]:+.4f} L/T={q[0][2]:.2f} S in [{q[0][3]:.3f},{q[0][4]:.3f}]  next {q[1][1]:+.4f} {q[2][1]:+.4f}')
