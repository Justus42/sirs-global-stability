"""Equation (3): gamma y = b Z' + a Z + int (Z(t)-Z(t-u)) mu(du).
A: exact mu of infinite mass near 0. 1/P^ = (l + 3 sqrt(l) + 2)/c, i.e. mu(du) = (3/(2 sqrt(pi)) u^(-3/2) du)/c, P = c(2E(2 sqrt t)-E(sqrt t)), E=erfcx
   (vertical drop at 0, tail t^(-3/2), jump 1-c at 0). Quadrature, no transform used.
B: mu from the lemma's own discretisation (Kaluza coefficients c_n) for P = c exp(-2.5 sqrt t) and a piecewise constant falling hazard, h -> 0."""
import numpy as np
from scipy.special import erfcx
from scipy.interpolate import CubicSpline
g=1.7; bump=lambda t:.3+.1*np.exp(-t*t)+.06*np.exp(-(t+3)**2/4); dbump=lambda t:-.2*t*np.exp(-t*t)-.03*(t+3)*np.exp(-(t+3)**2/4)
gx,gw=np.polynomial.legendre.leggauss(40)
def comp(f,edges):   # composite Gauss-Legendre
    e=np.asarray(edges); a,b=e[:-1,None],e[1:,None]; X=(a+b)/2+(b-a)/2*gx; return ((b-a)/2*gw*f(X)).sum()
W=np.r_[0,np.geomspace(1e-3,1,8),np.arange(1.5,9,.25)]      # w=sqrt(u); the bumps are gone for u>80 (|t|<=6)
for c in (1.,.6):
    P=lambda t:c*(2*erfcx(2*np.sqrt(t))-erfcx(np.sqrt(t))); T=c/2
    d=lambda t:g*comp(lambda w:2*w*P(w*w)*(bump(t-w*w)-.3),W)       # Z - 0.3 gamma T
    dZ=lambda t:g*comp(lambda w:2*w*P(w*w)*dbump(t-w*w),W)
    err=0
    for t in (-3.3,-1.,0.,.4,2.,6.):
        dt=d(t); dt1=dZ(t)
        def I(w): return np.vectorize(lambda s:(dt-d(t-s*s))/s**2)(w)
        # split: for u>U use int mu exactly for dt, d(t-u)=0 there (no past before the bumps)
        E=np.r_[1e-3,np.geomspace(3e-3,.5,6),np.arange(.75,6.01,.25)]; near=1e-3*dt1
        U=36.; s=2*(3/(2*np.sqrt(np.pi)))*(near+comp(I,E))
        far=3/np.sqrt(np.pi)*dt/np.sqrt(U)-3/(2*np.sqrt(np.pi))*comp(lambda w:2*w*np.vectorize(d)(t-w*w)/w**3,np.arange(6,14,1.))
        rhs=(dt1+2*(.3*g*T+dt)+s+far)/c; err=max(err,abs(rhs-g*bump(t)))
    print(f'A c={c}: largest error of (3) at six times {err:.1e}; error if mu is left out {abs((dt1+2*(.3*g*T+dt))/c-g*bump(t)):.1e}')
def kal(a):
    n=len(a); inv=np.zeros(n); inv[0]=1
    for k in range(1,n): inv[k]=-a[1:k+1]@inv[k-1::-1]
    return -inv[1:]
y=lambda t:.3+.1*np.tanh(t)+.05*np.sin(1.7*t)+.03*np.cos(.6*t); yd=lambda t:.1/np.cosh(np.clip(t,-300,300))**2+.085*np.cos(1.7*t)-.018*np.sin(.6*t)
hz=[2.,.8,.5]; br=[0,.7,2.]
def G(kind,t):
    if kind=='exp(-2.5 sqrt t)': return np.exp(-2.5*np.sqrt(t))
    return np.exp(-sum(hz[j]*np.clip(t-br[j],0,(br[j+1]-br[j]) if j<2 else np.inf) for j in range(3)))
for kind in ('exp(-2.5 sqrt t)','piecewise hazard'):
    c=.7; b=1/c; Ed=np.r_[0,np.geomspace(1e-3,.8,10),np.sqrt([.7]),np.arange(1,7.6,.1),np.sqrt(2)]; Ed=np.unique(Ed)
    X=((Ed[:-1,None]+Ed[1:,None])/2+(Ed[1:,None]-Ed[:-1,None])/2*gx).ravel(); WW=((Ed[1:,None]-Ed[:-1,None])/2*gw).ravel()*2*X*c*G(kind,X*X); T=WW.sum()
    Z=lambda t:g*(y(np.asarray(t)[...,None]-X*X)@WW); Zp=lambda t:g*(yd(np.asarray(t)[...,None]-X*X)@WW)
    tg=np.arange(-53,2.02,.01); Zs=CubicSpline(tg,Z(tg))
    for h in ((.01,.0025,.000625) if kind[0]=='e' else (.04,.01,.0025)):
        n=int(50/h); a=G(kind,np.arange(n)*h); a[0]=1; k=kal(a); e=[]; tot=[]
        for t in (-2.,.3,1.9):
            Zt=Z(t); past=Zs(t-h*np.arange(1,n))
            mu=(k[1:]/h*(Zt-past[1:])).sum(); e.append(abs(b*(Zp(t)+T**-1*c*Zt+mu)-g*y(t))); tot.append(abs((Zt-k@past)/h/c-g*y(t)))
        print(f'B {kind}, h={h}: smallest c_n {k.min():.1e}, mass of mu_h away from drift {k[1:].sum()/h:.1f}, (1-sum c)/h={(1-k.sum())/h:.4f} vs c/T={c/T:.4f}, error of (3) {max(e):.1e}, with drift taken from c_1 as well {max(tot):.1e}')
