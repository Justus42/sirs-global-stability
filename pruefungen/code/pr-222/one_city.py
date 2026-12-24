"""Reviewer's check of SATZ.md sections 4.1-4.4, written from the statement only.
a) symbolic identity, b) partial fractions with 60 digits, c) periodic courses, compared with the EXACT remainder, not only with the sign."""
import sympy as sp, mpmath as mp, numpy as np, random
# a) F(1-m/y) = d/dt[H-g] + rho R + gamma[...], with x,z free: y'=xF-gy, N'=rho-gy
y,N,m,g,rho,F=sp.symbols('y N m g rho F',positive=True); x=N-y; ell=sp.log(y)-sp.log(x)-sp.log(m)+sp.log(N-m)
H=-sp.log(x)-(m/N)*(sp.log(y)-sp.log(x)); dg=-1/N+m/N**2*(sp.log(m)-sp.log(N-m)); R=((y-m)/x-m/N*ell)/N
yd=x*F-g*y; Nd=rho-g*y
d=F*(1-m/y)-(sp.diff(H,y)*yd+(sp.diff(H,N)-dg)*Nd+rho*R+g*(m/N**2*y*ell+(y-m)/N))
print('a) identity:',sp.simplify(sp.expand(d)),'| R_y:',sp.simplify(sp.diff(R,y)-(y-m)/(x**2*y)),'| convexity:',sp.simplify(sp.diff(y*ell,y,2)-(1/y+2/x+y/x**2)))
# b) signs of rho_j, sigma_j and reconstruction, including nearly equal rates and tiny shares
mp.mp.dps=60; random.seed(1); worst=0; mr=ms=mp.inf; cnt=0
def bis(f,a,b):
    fa=f(a)
    for _ in range(400):
        c=(a+b)/2
        if f(c)*fa>0: a=c
        else: b=c
    return (a+b)/2
for trial in range(300):
    K=random.randint(1,6); dl=[mp.mpf(10)**random.uniform(-4,3) for _ in range(K)]
    if K>1 and trial%5==0: dl[1]=dl[0]*(1+mp.mpf(10)**-6)
    dl.sort(); p=[mp.mpf(10)**random.uniform(-8,0) for _ in range(K)]; s=sum(p); p=[q/s for q in p]; ga=mp.mpf(10)**random.uniform(-3,3)
    P=lambda l:sum(q/(l+e) for q,e in zip(p,dl)); dP=lambda l:-sum(q/(l+e)**2 for q,e in zip(p,dl)); T=P(0)
    def roots(f,left):
        out=[]
        for a,b in zip(dl[:-1],dl[1:]): h=(b-a)*mp.mpf(10)**-40; out.append(-bis(f,-b+h,-a-h))
        if left: h=dl[-1]*mp.mpf(10)**-40; out.append(-bis(f,-(dl[-1]+2*ga+1),-dl[-1]-h))
        return out
    eta=roots(lambda l:1+ga*P(l),True); r=[-1/(ga*dP(-e)) for e in eta]
    sj=roots(P,False); sg=[-1/(dP(-q)*q) for q in sj]
    assert len(eta)==K and len(sj)==K-1
    mr=min([mr]+r); ms=min([ms]+sg)
    for l in (mp.mpc(.3,1.7),mp.mpc(0,20),mp.mpf(5)):
        e1=abs(1/(1+ga*P(l))-(1-sum(a/(l+b) for a,b in zip(r,eta)))); e2=abs(1/P(l)/(l+1/T+sum(a*l/(l+b) for a,b in zip(sg,sj)))-1); worst=max(worst,e1,e2)
    worst=max(worst,abs(1-sum(a/b for a,b in zip(r,eta))-1/(1+ga*T))); cnt+=1
print('b) %d mixtures: min rho_j %s, min sigma_j %s, worst reconstruction error %s'%(cnt,mp.nstr(mr,3),mp.nstr(ms,3),mp.nstr(worst,3)))
# c) periodic courses y=exp(trig. polynomial), Z=g*P*y by Fourier, scaled so that x>0; F=(y'+g y)/x
rng=np.random.default_rng(7); n=8192; k=np.fft.fftfreq(n,1/n); tt=np.arange(n)/n; E=lambda q:q.mean()
idmax=0; low=np.inf; low1=np.inf; bad=0; used=0; nm=np.inf; bad44=0
for trial in range(6000):
    J=rng.integers(1,7); amp=10**rng.uniform(-2,1); b=sum(rng.normal()*np.cos(2*np.pi*(j*tt+rng.random()))/j for j in range(1,J+1)); yy=np.exp(amp*(b-b.max()))
    L=10**rng.uniform(-1,2.5); w=2j*np.pi*k/L; ga=10**rng.uniform(-1,2.5); K=rng.integers(1,6); dd=10**rng.uniform(-3,1.5,K); pp=rng.dirichlet(np.full(K,.5))
    U=ga*pp[:,None]*np.fft.fft(yy)/(w+dd[:,None]); z=np.fft.ifft(U,axis=1).real; Z=z.sum(0); c=(1-10**rng.uniform(-4,-.02))/(yy+Z).max()
    yd=np.fft.ifft(w*np.fft.fft(yy)).real
    if (yd+ga*yy<=1e-9*yy).any(): continue            # F must be positive
    Y=c*yy; Z=c*Z; rh=(dd[:,None]*c*z).sum(0); N_=1-Z; X=N_-Y; F_=c*(yd+ga*yy)/X; m_=E(Y); used+=1; nm=min(nm,(N_/m_).min())
    lhs=E(F_)-m_*E(F_/Y); l=np.log(Y/X)-np.log(m_/(N_-m_)); R_=((Y-m_)/X-m_/N_*l)/N_
    rhs=E(rh*R_)+ga*E(m_/N_**2*Y*l+(Y-m_)/N_); t44=ga*E((Y-m_)/(N_-m_)); scale=E(F_)
    idmax=max(idmax,abs(lhs-rhs)/scale); low=min(low,lhs/scale); low1=min(low1,(lhs-E(rh*R_)-t44)/scale); bad+=lhs<-1e-10*scale; bad44+=t44<-1e-10*scale
print('c) %d courses: identity error %.1e, min (4.1) %.2e, min (1) %.2e, min N/m %.4f, violations 4.1: %d, 4.4: %d'%(used,idmax,low,low1,nm,bad,bad44))

# d) positive control for (4.1): F = beta*y^(1-e) gives E F - m E[F/y] = beta*Cov(y, y^-e) < 0 on every non-constant course. Three stages have such a course, mixtures must not.
from scipy.integrate import solve_ivp
def course(chain,e,be=415.,ga=400.):
    if chain: A=np.array([[-1.,0,0],[1,-1,0],[0,1,-1]]); q=np.array([1.,0,0])
    else: A=-np.diag([.2,1.,5.]); q=np.array([.2,.5,.3])
    def f(t,u): y=u[0]; X=1-u.sum(); return np.r_[be*X*y**(1-e)-ga*y,A@u[1:]+q*ga*y]
    y0=4.5e-5
    s=solve_ivp(f,(0,1500),[y0,.0122,.0122,.0122],method='LSODA',rtol=1e-9,atol=1e-14,t_eval=np.linspace(1400,1500,400001))
    y=s.y[0]; F=be*y**(1-e); return (F.mean()-y.mean()*(F/y).mean())/F.mean(), y.max()/y.min()
for nm,c in (('three stages',True),('mixture',False)):
    print('d) %s, F=beta*y^(1-2e-5): (E F - m E[F/y])/E F = %.3e, y max/min = %.4f'%((nm,)+course(c,2e-5)))
