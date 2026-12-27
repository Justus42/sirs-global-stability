"""Explicit periodic waves for gamma-distributed protection (mean T=1, shape k>2), Newton in Fourier space.
Model on the circle: S=1-P*J, J=S*R0*(lam*J), lam = narrow bump at delay d (Fourier factor exp(-i w d-(s w)^2/2)).
Hint, not a proof. Negative control: shape k<=2 must give no wave."""
import numpy as np
from scipy.optimize import least_squares
def run(k,om,s,a,M=12):
    n=np.arange(M+1); w=n*om
    Ph=np.ones(M+1,complex); z=1j*w[1:]; Ph[1:]=(1-(1+z/k)**(-k))/z
    N=8*M; 
    def syn(c):
        X=np.zeros(N//2+1,complex); X[:M+1]=c; return np.fft.irfft(X,N)*N
    def ana(x): return np.fft.rfft(x)/N
    def unpack(v):
        R0,d,m=v[:3]; c=np.zeros(M+1,complex); c[0]=m; c[1]=a*m/2
        c[2:]=m*(v[3:3+M-1]+1j*v[3+M-1:]); return R0,d,c
    def res(v,full=False):
        R0,d,c=unpack(v); J=syn(c); S=1-syn(Ph*c); F=R0*syn(c*np.exp(-1j*w*d-(s*w)**2/2))
        r=ana(J-S*F)
        if full: return J,S,F,np.abs(J-S*F).max()
        r=r[:M+1]/abs(c[0]); return np.r_[r.real,r.imag[1:]]
    # linear start: |1+F Ph1| = |lam1|, minus branch
    P1=Ph[1]; A=abs(P1)**2;B=2*P1.real;C=1-np.exp(-(s*om)**2)
    D=B*B-4*A*C
    if B>=0 or D<0: return None
    out=[]
    for sg in (1,-1):
        F=(-B+sg*np.sqrt(D))/(2*A); l=1+F*P1; d=(-np.angle(l))%(2*np.pi)/om
        R0=1+F; v=np.r_[R0,d,1-1/R0,np.zeros(2*(M-1))]
        q=least_squares(res,v,xtol=1e-15,ftol=1e-15,gtol=1e-15)
        J,S,F_,e=res(q.x,True); out.append((q.x[0],q.x[1],J.min()/J.mean(),J.max()/J.mean(),S.min(),e/J.mean()))
    return out
for k,om,s,a in ((4,6.,.002,.2),(3,8.,.0005,.1),(2.5,12.,.0001,.05),(2.2,30.,.000005,.02),(2,20.,1e-6,.05),(1.5,20.,1e-6,.05)):
    print('shape',k,'cv %.0f%%'%(100/np.sqrt(k)),'period/T %.2f'%(2*np.pi/om)); r=run(k,om,s,a)
    print('   none (linear condition cannot be met)' if r is None else '\n'.join('   R0=%.4f delay=%.4f J/mean in [%.3f,%.3f] minS=%.3f residual=%.1e'%t for t in r))
