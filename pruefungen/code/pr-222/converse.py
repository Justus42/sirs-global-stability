"""Reviewer's check of section 7 (converse, weak coupling) and section 8, written from the statement only."""
import numpy as np, mpmath as mp
from scipy.optimize import brentq
rng=np.random.default_rng(3)
def certain(s,d): return (lambda l:(1-np.exp(-s*l))/l+np.exp(-s*l)/(l+d)), s+1/d
def erlang(m,d): return (lambda l:(1-(d/(l+d))**m)/l), m/d
def steps(ts,ps): return (lambda l:(1-sum(p*np.exp(-t*l) for t,p in zip(ts,ps)))/l), float(np.dot(ts,ps))
def mix(d,p): return (lambda l:sum(q/(l+e) for q,e in zip(p,d))), float(sum(q/e for q,e in zip(p,d)))
w=np.linspace(1e-3,400,800001)
print('section 8, min Re P^(iw):')
for nm,(P,T) in {'certain .1 + exp(1)':certain(.1,1.),'certain .01 + exp(1)':certain(.01,1.),'three stages':erlang(3,1.)}.items():
    v=P(1j*w).real; i=v.argmin(); print('  %s: %.4e at w=%.3f, unstable for gamma > %.0f'%(nm,v[i],w[i],-1/v[i]))
for a,b in ((1,1),(1,5)):   # two stages: Re P^ = ab(a+b)/((a^2+w^2)(b^2+w^2)); lower constant (1/pi) int w^2 Re P^ must be ab/2, since 1-P ~ ab t^2/2
    print('  two stages %g,%g: constant %.8f, expected %.8f'%(a,b,float(mp.quad(lambda u:u*u*a*b*(a+b)/((a*a+u*u)*(b*b+u*u)),[0,1,10,mp.inf])/mp.pi),a*b/2))
print('section 7:'); res=[]; fail=0
for trial in range(400):
    f=trial%4
    if f==0: P,T=certain(10**rng.uniform(-1,1),10**rng.uniform(-1,1))
    elif f==1: P,T=erlang(int(rng.integers(3,9)),10**rng.uniform(-1,1))
    elif f==2: q=rng.random(); P,T=steps([1.,1+3*rng.random()],[q,1-q])
    else: P,T=steps(np.sort(rng.uniform(.5,5,5)),rng.dirichlet(np.ones(5)))
    W_=np.linspace(.01,60,60000)/T; v=P(1j*W_).real; i=v.argmin(); om=W_[i]; ga=1/(-v[i])*(1+10**rng.uniform(-1.5,.7))
    chi=lambda e:1+ga*P(e+1j*om).real+e*ga*abs(P(e+1j*om).imag)/om
    e=brentq(chi,1e-13,1e6); l0=e+1j*om; b=om/(ga*abs(P(l0).imag)); be=ga+b*(1+ga*T); r1=abs(l0+b*(1+ga*P(l0)))/abs(l0)
    n=int(rng.integers(2,5)); g=np.r_[ga,10**rng.uniform(-1,1.5,n-1)]; Ps=[P]; Ts=[T]
    for j in range(1,n):
        K=rng.integers(1,4); q=mix(10**rng.uniform(-2,1,K),rng.dirichlet(np.ones(K))); Ps.append(q[0]); Ts.append(q[1])
    Ts=np.array(Ts); ok=False
    for ep in 10.**np.arange(-3,-9,-1):
        Wn=np.full((n,n),ep); Wn[0,0]=be
        for j in range(1,n): Wn[j,j]=g[j]*.5*rng.random()
        y=np.full(n,.5/(1+g*Ts).max())
        for _ in range(200000):
            Fv=Wn@y; y2=Fv/(g+Fv*(1+g*Ts))
            if np.abs(y2/y-1).max()<1e-14: break
            y=y2
        x=1-(1+g*Ts)*y; Fv=Wn@y
        D=lambda l:np.linalg.det((np.diag([l+g[j]+Fv[j]*(1+g[j]*Ps[j](l)) for j in range(n)])-x[:,None]*Wn)/np.r_[abs(l0),np.abs(l0+g[1:])][:,None])
        l=l0
        for _ in range(60):
            h=1e-6*abs(l); dl=D(l)/((D(l+h)-D(l-h))/(2*h)); l=l-dl
            if abs(dl)<1e-13*abs(l): break
        if l.real>0 and abs(D(l))<1e-8 and abs(l-l0)<.5*abs(l0): ok=True; break
    fail+=not ok; res.append((r1,ep,abs(l-l0)/abs(l0)))
r=np.array(res); print('  400 violating curves (certain phase, 3-8 stages, fixed durations), 2-4 cities: worst residual one city %.1e, no unstable network found: %d, weakest coupling needed %.0e'%(r[:,0].max(),fail,r[:,1].min()))
# three stages 152,133,1,1,1 as ODE with a second city: eigenvalue of full matrix
def lead(ep,W22=.5):
    W=np.array([[152.,ep],[ep,W22]]); g=np.array([133.,1.]); T=np.array([3.,1.]); y=np.array([3e-4,1e-6])
    for _ in range(4000000):
        F=W@y; y2=F/(g+F*(1+g*T))
        if np.abs(y2/y-1).max()<1e-15: break
        y=y2
    x=1-(1+g*T)*y; F=W@y; A=np.zeros((6,6)); own=[0,0,0,0,1,1]; A[1,0]=133; A[4,4]=A[0,0]=0
    for k in (1,2,3): A[k,k]=-1
    A[2,1]=A[3,2]=1; A[5,4]=1; A[5,5]=-1
    for i,r in ((0,0),(1,4)):
        for k in range(6):
            if own[k]==i: A[r,k]-=F[i]
        A[r,0]+=x[i]*W[i,0]; A[r,4]+=x[i]*W[i,1]; A[r,r]-=g[i]
    return np.linalg.eigvals(A).real.max()
print('  three-stage example, leading real part:',{e:round(float(lead(e)),5) for e in (1e-3,1e-2,1e-1)})
