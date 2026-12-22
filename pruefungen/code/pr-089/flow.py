# Networks mixing all admitted city types (closed; equal death rates; delta = 0; (6) with (D); (A) and (D) without (6)); equilibrium by fixed point; V evaluated along numerically integrated trajectories.
# up: V increased somewhere.  conv: end point within 1e-3 of the equilibrium.  fail: solver stopped after 2 s or left x > 0.  sub: eta fell below the smallest x.
# Third argument: control, weight K replaced by 0.3 K.
import numpy as np, sys, time
from scipy.integrate import solve_ivp
seed,count,ctl=int(sys.argv[1]),int(sys.argv[2]),len(sys.argv)>3
rng=np.random.default_rng(seed)
def rho(r,d,gd): s=r+d; return 2*(r*d-gd)/(s+np.sqrt((r-d)**2+4*gd))
def city():
    k=rng.integers(0,5)
    while True:
        a,g,dl=10**rng.uniform(-1.3,1.3,3); p=q=0.
        if k==0: a=0.                       # closed
        if k==2: dl=0.; p,q=a*(10**rng.uniform(-1,1,2)-.09)   # delta=0, any death rates
        if k==3: p,q=a*10**rng.uniform(-2,1.5,2)              # (6)
        if k==4: p,q=a*(10**rng.uniform(-1,1,2)-1)            # not (6)
        r,d=a+p+g,a+q+dl; s=rho(r,d,g*dl)
        if k==0: s=0.
        if k<3: return k,a,g,dl,r,d,s
        if (s>a*1.001) and s*(d-s)<=a*d and (k==3 or min(p,q)<0): return k,a,g,dl,r,d,s
stat=dict(nets=0,up=0,conv=0,fail=0,sub=0); worst=-9; mult=0
while stat['nets']+mult<count:
    n=rng.integers(1,5); c=[city() for _ in range(n)]
    k=np.array([t[0] for t in c]); a,g,dl,r,d,s=np.array([t[1:] for t in c]).T
    W=rng.random((n,n))**3*(rng.random((n,n))<.6)
    for i in range(n): W[i,(i+1)%n]+=.1
    e=10**rng.uniform(-1,.9,n); e=np.where(abs(e-1)<.02,1.1,e); sat=10**rng.uniform(-1,1.5,(n,n))*(rng.random((n,n))<.7)
    f=lambda x:np.maximum(x,0)**e
    gg=lambda y:y[None,:]/(1+sat*y[None,:])
    # R0
    M=W*1/r[:,None]; R0=max(abs(np.linalg.eigvals(M))); W=W*(1+10**rng.uniform(-1,1.5))/R0
    F=lambda y:(W*gg(y)).sum(1)
    T=np.where(a>0,(1-dl*g/(d*r))/np.where(a>0,a,1),1/g+1/np.where(dl>0,dl,1))
    def phi(Fv):          # J=f(1-TJ)F by bisection
        lo,hi=np.zeros(n),1/T
        for _ in range(60):
            m=(lo+hi)/2; up=f(1-T*m)*Fv>m; lo=np.where(up,m,lo); hi=np.where(up,hi,m)
        return (lo+hi)/2
    sols=[]
    for J in (1e-6/T,.999/T):
        for _ in range(4000):
            Jn=phi(F(J/r)); dlt=np.max(abs(Jn/J-1)); J=Jn
            if dlt<1e-13: break
        sols.append(J)
    if dlt>1e-10 or np.max(abs(sols[0]/sols[1]-1))>1e-6: mult+=1; continue
    J=sols[1]; xs=1-T*J; ys=J/r; zs=g*ys/d
    al=W*gg(ys)/F(ys)[:,None]; w_,v_=np.linalg.eig(al.T); B=abs(np.real(v_[:,np.argmax(w_.real)])); cc=B/J
    ok=dl>0; lam=np.where(ok,dl/np.where(ok,d-s,1),0); K=np.where(ok,(d-s)/(r+d-s),0.)
    if ctl: K=K*.3
    op=k>=3; kap=np.where(op,K*r*(s-a)/np.where(s>0,s,1)**2,0)
    P=lambda q:(q-xs)-xs**e*(q**(1-e)-xs**(1-e))/(1-e)
    x0=rng.random(n)*.98+.01; tot=np.where(op,x0+(1-x0)*rng.random(n),1.); y0=(tot-x0)*(10**rng.uniform(-2,0,n))*.999; z0=np.where(op,(tot-x0-y0)/np.where(ok,lam,1),tot-x0-y0)
    t1=time.time()
    def rhs(t,u):
        if time.time()-t1>2: raise TimeoutError
        x,y,z=u[:n],np.exp(u[n:2*n]),u[2*n:]; Jn=f(x)*F(y)
        return np.r_[a*(1-x)+dl*z-Jn,Jn/y-r,g*y-d*z]
    rate=np.min(np.r_[a[a>0],r,d,np.where(op,s,9)]); 
    try: sol=solve_ivp(rhs,(0,60/rate),np.r_[x0,np.log(y0),z0],method='LSODA',rtol=1e-10,atol=1e-13)
    except TimeoutError: stat['nets']+=1; stat['fail']+=1; continue
    stat['nets']+=1
    if sol.status!=0 or not np.isfinite(sol.y).all() or sol.y[:n].min()<=0: stat['fail']+=1; continue
    X,Y,Z=sol.y[:n].T,np.exp(sol.y[n:2*n]).T,sol.y[2*n:].T
    xm=np.minimum(X.min(0),xs)
    et=np.where(op,xs+s/np.where(op,s-a,1)*(X-xs+Y-ys+lam*(Z-zs)),xs)
    Pe=np.where(et>=xm,P(np.maximum(et,xm)),P(xm)+(1-(xs/xm)**e)*(et-xm))
    stat['sub']+=bool((et<xm).any())
    V=(cc*((1-K)*P(X)+Y-ys-ys*np.log(Y/ys)+kap*Pe)).sum(1); V=V/V.max()
    inc=np.diff(V).max(); assert np.isfinite(inc); worst=max(worst,inc); stat['up']+=inc>1e-7
    stat['conv']+=max(abs(X[-1]-xs).max(),abs(np.log(Y[-1]/ys)).max())<1e-3
print(seed,'control' if ctl else 'mixed',stat,'fixed point trouble',mult,'largest increase of V/Vmax',worst)
