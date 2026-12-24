"""Random periodic courses: one-city inequality E[F] - m E[F/y] >= gamma E[(y-m)/(N-m)] >= 0, N > m, for mixtures. Control: chains with 3 stages (hazard rises)."""
import numpy as np
rng=np.random.default_rng(5); n=4096; k=np.fft.rfftfreq(n,1/n)
def course(L):
    t=np.arange(n)/n; b=sum(rng.normal()*rng.choice([.3,1,2,4])*np.cos(2*np.pi*(j*t+rng.random())) for j in range(1,rng.integers(2,9)))
    r=np.exp(b-b.max()); r/=r.mean(); R=np.fft.rfft(r-1); R[0]=0; ik=2j*np.pi*k/L; ik[0]=1; a=np.fft.irfft(R/ik,n); return np.exp(a-a.max()),r
def Phat(kind,L):
    iw=2j*np.pi*k/L; mm=rng.integers(1,6)
    if kind=='mix': d=np.exp(rng.uniform(-6,3,mm)); p=rng.dirichlet(np.full(mm,.6)); return (p[:,None]/(iw+d[:,None])).sum(0)
    if kind=='falling hazard':   # piecewise constant, non-increasing hazard, not a mixture of exponentials
        J=mm+1; hz=np.sort(np.exp(rng.uniform(-6,3,J)))[::-1]; br=np.r_[0,np.cumsum(rng.exponential(size=J-1)/hz[:-1])]; P0=1.; out=0
        for j in range(J):
            z=iw+hz[j]; e=np.exp(-iw*br[j])*P0
            if j<J-1: D=br[j+1]-br[j]; out=out+e*(1-np.exp(-z*D))/z; P0*=np.exp(-hz[j]*D)
            else: out=out+e/z
        return out
    d=np.exp(rng.uniform(-5,1)); q=1/(1+iw/d); return sum(q**j for j in range(1,4))/d
for kind in ('mix','falling hazard','chain3'):
    worst=[np.inf]*4; neg=0; cnt=4000
    for _ in range(cnt):
        L=np.exp(rng.uniform(np.log(.2),np.log(60))); y,r=course(L)
        U=y+np.fft.irfft(Phat(kind,L)*np.fft.rfft(y),n); sc=1/U.max()*(1-10**rng.uniform(-3,-.01)); Y=y*sc; N_=1-sc*(U-y); x=N_-Y; m=Y.mean(); F=Y*r/x
        a=(F.mean()-m*(F/Y).mean())/F.mean(); b=((Y-m)/(N_-m)).mean()/F.mean() if (N_>m).all() else np.nan
        worst[0]=min(worst[0],a); worst[1]=min(worst[1],b if b==b else np.inf); worst[2]=min(worst[2],a-b if b==b else np.inf); worst[3]=min(worst[3],(N_/m).min()); neg+=a<-1e-9
    print(kind,cnt,'courses: min (E F - m E F/y)/E F = %.3e, min lower bound = %.3e, min difference = %.3e, min N/m = %.4f, negative: %d'%(*worst,neg))
