"""V' <= 0 with outside force h, for all rates with explicit city functions: kappa<=gamma and delta=0 (from
impfung-netz-alle-raten/SATZ.md) and kappa>gamma, condition (0) (impfung-netz-kappa-gross/SATZ.md). (Q) holds, but h may be
positive in one city only and as small as 1e-12, networks may be reducible. Usage: lyap.py SEED MODE"""
import numpy as np, sys
from scipy.optimize import brentq
from common import Net
rng=np.random.default_rng(int(sys.argv[1])); mode=sys.argv[2]
def cityU(i,ra,x_,a_,y_,X):
    """returns function (x,a,y,dx,da,dy)-> dU/dtau; quantities divided by X"""
    al,ka,ga,de,nu=ra; r0=al+ka; G0=r0*ga/(al+ga); al,ka,ga,de,nu=[v/G0 for v in ra]; r=al+ka; m=al+ga
    M=(a_+y_)/X; ls=x_/X/M; as_,ys=a_/(a_+y_),y_/(a_+y_); H=(nu+de)/(1+de); P=1/(ls*H); 
    n=nu*ls; b=1+n; Rr=1+(1/(x_/X)-1); PP=Rr-1; pp=PP/Rr
    assert abs(as_-1/r)<1e-6 and abs(ls*H*PP-1)<1e-5*max(1,1/PP), (as_*r,ls*H*PP)
    if de==0 or ka<=ga:
        th=ga/r; zs=b/de if de>0 else 0.; eps=1/(2+ls+zs) if de>0 else .5
        w=lambda t:np.where(t>=-1+eps,t/np.maximum(1+t,eps),-(1-eps)/eps)
        def dU(s,e,v,ds,de_,dv,z,dz):
            out=w(th*(e/v-1))*(de_/e-dv/v)/r
            if de>0:
                Q=z-zs
                if nu<=1: g=np.where(Q>0,H*pp*de*Q/(1+de*Q),np.where(Q>-1/de,b/(ls*Rr)*Q/z,Q/z))
                else: g=Q/z
                out=out+(0 if mode=='noS' else 1)*g*dz
            return out
        return dU,G0,M
    D=ka-nu; lam=ka-1; zs=b/de; th=n/b; c0=lam/(D*ls); eta1=m/(de*D)
    E=lambda t:nu+de+(nu-1)*t*de; G=lambda t:ls*de*D*(m-t*de*D)/(m*b*E(t)); be=lambda t:b*((ka+de)/(de*D*ls)+c0*t)
    gg=lambda t:(G(t)*be(t) if be(t)>=1 else G(t)*(1+th*be(t))/(1+th))-1
    eta=brentq(gg,0,eta1*(1-1e-14),xtol=1e-16*eta1,rtol=1e-14); B=be(eta); q=max(1,B); d=1+B; EE=E(eta)
    chi=lambda z:np.where(z>=1,z**-.5,1-.5*np.log(z))
    def dU(s,e,v,ds,de_,dv,z,dz):
        ze=z/zs; Z=v-1-eta*de*(z-zs); Mm=d-c0*Z; assert (Mm>0).all()
        sg=((1-th)*(1-chi(ze)**2)+th*(1-1/ze))/q
        return b*b/(de*D*ls)*sg*dz/zs+(1+(0 if mode=='noTheta' else th*B))*de*D/(m*EE)*(d/Mm-1)*(dv-eta*de*dz)
    return dU,G0,M
bad=nets=0; worst=-9; kinds=[0,0,0]; nst=0
while nets<400:
    n=rng.integers(1,5); sc=rng.choice([1.,2.5]); r=lambda s=sc:np.exp(rng.normal(0,s,n))
    al,ka,ga,de,nu,mu=r(),r(),r(),r(),r()*(rng.random(n)<.8),r()*(rng.random(n)<.5)
    de=np.where((rng.random(n)<.15)&(mu>0),0.,de); k=ka+mu; g=ga+mu; v=nu+mu; rr=al+k
    ok=(k<=g)|(de==0)|((v<k)&(de*(k-v)>1.0001*(g-v)*(rr-v)))
    if not ok.all(): continue
    WA=np.exp(rng.normal(0,1.5,(n,n)))*(rng.random((n,n))<.5); WI=np.exp(rng.normal(0,1.5,(n,n)))*(rng.random((n,n))<.5)
    h=np.zeros(n); h[rng.random(n)<rng.choice([.3,1.])]=1; h*=10**rng.uniform(-12,1,n)
    reach=h>0
    for _ in range(n): reach=reach|((WA+WI)@reach>0)
    if not reach.all(): continue
    N=Net(al,ka,ga,de,nu,mu,WA,WI,h=h)
    if rng.random()<.4:
        R=N.R0()
        if R>0: t=(1+rng.normal(0,1e-3))/R; N.WA*=t; N.WI*=t      # R0 near 1
    u=N.eq(it=20000); xs,as_,ys,zz=u.reshape(4,n); J=xs*(h+N.WA@as_+N.WI@ys)
    if max(abs(N.F(0,u)))>1e-12*min(J) or min(J)<1e-9: continue       # equilibrium not accurate enough for the test
    X=(de+mu)/(de+mu+nu); Mx=xs[:,None]*(N.WA*as_+N.WI*ys); Pm=Mx/J[:,None]; bw=np.linalg.solve(np.eye(n)-Pm.T,np.ones(n)); c=bw/J
    if mode=='ctrlc': c=1/J
    q=c@(xs[:,None]*N.WI*ys)
    try: Us=[cityU(i,(al[i],k[i],g[i],de[i],v[i]),xs[i],as_[i],ys[i],X[i]) for i in range(n)]
    except AssertionError as err: continue
    for i in range(n): kinds[0 if de[i]==0 else 1 if k[i]<=g[i] else 2]+=1
    st=3000; dev=np.exp(rng.normal(0,1,(st,3,n))*10**rng.uniform(-2.5,.7,(st,1,1))*rng.choice([0,1],(st,3,n),p=[.25,.75])); dev[::3,2]=dev[::3,1]
    x,a,y=xs*dev[:,0],as_*dev[:,1],ys*dev[:,2]
    zw=np.where(de>0,(1+mu/np.where(de>0,de,1))-x-a-y,1.)           # model coordinates: z + mu/delta > 0
    m=(abs(dev-1).max((1,2))>1e-3)&(x<=X).all(1)&(zw>0).all(1)&((a+y)<=1e3).all(1); x,a,y=x[m],a[m],y[m]
    if len(x)<10: continue
    f=h+a@N.WA.T+y@N.WI.T; Jt=x*f; z=1-x-a-y
    dx=mu*(1-x)-nu*x+de*z-Jt; da=Jt-N.r*a; dy=al*a-N.g*y; dz=-(dx+da+dy)
    s,e,vv=x/xs,a/as_,y/ys; T1=c*(1-1/s)*dx; T2=c*(1-1/e)*da; T3=q/(al*as_)*(1-1/vv)*dy; tot=T1+T2+T3; sca=abs(T1)+abs(T2)+abs(T3)
    for i in range(n):
        dU,G0,M=Us[i]; Mu=M*X[i]
        zi=((1+mu[i]/de[i])-x[:,i]-a[:,i]-y[:,i])/Mu if de[i]>0 else x[:,i]*0+1
        t=c[i]*J[i]*dU(s[:,i],e[:,i],vv[:,i],dx[:,i]/xs[i]/G0,da[:,i]/as_[i]/G0,dy[:,i]/ys[i]/G0,zi,dz[:,i]/Mu/G0); tot[:,i]+=t; sca[:,i]+=abs(t)
    val=(tot.sum(1)/(sca.sum(1)+1e-300)).max(); worst=max(worst,val); bad+=val>1e-8; nets+=1; nst+=len(x)
print(f"{mode}: networks with V' > 0: {bad} of {nets}, states {nst}, largest V'/scale {worst:.1e}, cities delta=0 / kappa<=gamma / kappa>gamma: {kinds}")
