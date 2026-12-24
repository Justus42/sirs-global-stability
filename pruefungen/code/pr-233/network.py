"""Direct simulation of (M) with the full memory (product rule: exact cell integrals of P), own scheme, special starts.
Kernels per city, all different: heavy  P=c(1+t/s)^(-p), 1.3<p<3 (jump 1-c at 0); drop  P=c exp(-(t/s)^q), q<1 (vertical drop);
steps  P=c exp(-H), piecewise constant falling hazard.  Control: P=1 up to s, then a constant hazard.
Starts: one city infected at 10^-12..10^-2, the others free of infection; one city with x(0)=0 (everybody immune); immune people recovered a time a ago: A(t)=A0 P(t+a)/P(a).
Reported: distance max|y/y*-1| over four consecutive windows, y* from the equilibrium equation alone (depends on P only through T)."""
import sys,numpy as np
kind,seed,B=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); rng=np.random.default_rng(seed); n=3; h=.1; N=16000
gx,gw=np.polynomial.legendre.leggauss(16); t=np.arange(N+1)*h
w=np.zeros((B*n,N)); tail=np.zeros((B*n,N+1)); A=np.zeros((B*n,N+1)); T=np.zeros(B*n); g=np.exp(rng.uniform(-1,.7,B*n))
A0=rng.uniform(0,.98,B*n); A0[::n]=1.                                   # city 0: x(0)=y(0)=0
A0[2::n]*=rng.integers(0,2,B)
for i in range(B*n):
    c=1. if rng.random()<.3 else rng.uniform(.2,1); s=np.exp(rng.uniform(0,3)); k=kind if kind=='control' else rng.choice(['heavy','drop','steps'])
    if k=='heavy': p=rng.uniform(1.3,3); f=lambda u:c*(1+u/s)**-p; Tt=c*s/(p-1)
    elif k=='drop':
        q=rng.uniform(.4,.9); f=lambda u:c*np.exp(-(u/s)**q); from math import gamma as G; Tt=c*s*G(1+1/q)
    elif k=='steps':
        hz=np.sort(np.exp(rng.uniform(-3,2,3)))[::-1]/s; br=np.r_[0,np.sort(rng.integers(1,400,2))*h]
        f=lambda u:c*np.exp(-sum(hz[j]*np.clip(u-br[j],0,(br[j+1]-br[j]) if j<2 else np.inf) for j in range(3)))
        e=np.exp(-hz[0]*br[1]); d=br[2]-br[1]; Tt=c*((1-e)/hz[0]+e*(1-np.exp(-hz[1]*d))/hz[1]+e*np.exp(-hz[1]*d)/hz[2])
    else: s=rng.uniform(25,60); s=round(s/h)*h; r=5/s; f=lambda u:np.exp(-r*np.clip(u-s,0,None)); Tt=s+1/r; g[i]=rng.uniform(2,4)
    v=(gx+1)/2; w[i]=(f((t[:-1,None]+h*v**2))*(gw*v*h)).sum(1); T[i]=Tt      # substitution u=v^2 in each cell
    a=np.exp(rng.uniform(-3,4)); A[i]=A0[i]*f(t+a)/f(a)
W=np.exp(rng.uniform(-4,1,(B,n,n)))*(rng.random((B,n,n))<.5)+np.exp(rng.uniform(-5,0,(B,1,1)))*np.roll(np.eye(n),1,0)
if kind=='control': W=.02*W+np.eye(n)
gb=g.reshape(B,n); W*=((1+np.exp(rng.uniform(-1.2,1.4,B)) if kind!='control' else rng.uniform(1.6,2.2,B))/np.abs(np.linalg.eigvals(W/gb[:,:,None])).max(1))[:,None,None]
ye=np.full((B,n),.5)
for _ in range(20000): Fe=np.einsum('bij,bj->bi',W,ye); ye=Fe/(gb+Fe*(1+gb*T.reshape(B,n)))
Y=np.zeros((B*n,N+1)); y=np.zeros((B,n)); y[:,1]=10**rng.uniform(-12,-2,B); y=y.ravel(); y=np.minimum(y,1-A0); Y[:,0]=y
F=lambda y:np.einsum('bij,bj->bi',W,y.reshape(B,n)).ravel()
mean=np.zeros((B*n,N)); x=1-y-A[:,0]; f0=x*F(y); x0=x.copy(); xmin=0; eg=np.exp(-g*h)
rev=np.zeros((B*n,N))   # rev[:,N-1-j]=cell mean of y in cell j, contiguous for the dot product
wr=w[:,::1]
for k in range(N):
    old=np.einsum('ij,ij->i',rev[:,N-k:],wr[:,1:k+1]) if k else 0.
    yp=y*eg+f0*(1-eg)/g
    for _ in range(3):
        x=1-yp-A[:,k+1]-g*(old+w[:,0]*(y+yp)/2); f1=x*F(yp); yp=(y+h/2*(f0-g*y+f1))/(1+g*h/2)
    rev[:,N-1-k]=(y+yp)/2; y=yp; f0=f1; Y[:,k+1]=y; xmin=min(xmin,x.min())
def quasi(k):   # equilibrium with the memory cut at t and the initially immune still protected at t: the slow target of a heavy tail
    Tk=w[:,:k].sum(1).reshape(B,n); a=1-A[:,k].reshape(B,n); q=ye.copy()
    for _ in range(20000): Fe=np.einsum('bij,bj->bi',W,q); q=a*Fe/(gb+Fe*(1+gb*Tk))
    return q
dq=[np.abs(Y[:,k].reshape(B,n)/quasi(k)-1).max(1) for k in (int(.3*N),N)]
d=np.abs(Y.reshape(B,n,-1)/ye[:,:,None]-1).max(1); win=[d[:,int(a*N):int(b*N)+1].max(1) for a,b in ((.2,.4),(.4,.6),(.6,.8),(.8,1))]
print(f'{kind} seed {seed}: {B} networks, horizon {N*h:.0f}, gamma T {(g*T).min():.1f}..{(g*T).max():.0f}, smallest x {xmin:.1e}, lowest positive y {Y[Y>0].min():.0e}, all cities infected at the end {bool((Y[:,-1]>1e-8).all())}')
print('   largest / median distance from y* in windows:',' '.join(f'{v.max():.1e}/{np.median(v):.1e}' for v in win),'| last window not below the first:',int((win[3]>=win[0]*.999).sum()),'(their largest distance %.1e)'%max([0]+list(win[3][win[3]>=win[0]*.999])))
print('   distance from the slowly moving equilibrium (memory cut at t), largest/median, at 0.3 and 1.0 of the horizon:',' '.join(f'{v.max():.1e}/{np.median(v):.1e}' for v in dq),'| in the networks of the last count, at the end: %.1e'%max([0]+list(dq[1][win[3]>=win[0]*.999])))
