"""Statement 4: chains and reducible networks, including a first part with R0 = 1 exactly, a first part never infected although
R0 > 1, and infected arrivals. The end state is compared with the equilibrium built part by part."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from common import Net
rng=np.random.default_rng(7)
def scale(N,i,R):                                   # own R0 of city i
    X=(N.de+N.mu*(1-N.p))/(N.de+N.mu+N.nu); K=X[i]*(N.WA[i,i]/N.r[i]+N.WI[i,i]*N.al[i]/(N.r[i]*N.g[i])); N.WA[i,i]*=R/K; N.WI[i,i]*=R/K
def run(name,Rs,links,inf,T,tol,C=8,ey0=None):
    worst=0; zero=[]
    for _ in range(C):
        n=len(Rs); r=lambda:np.exp(rng.normal(0,.7,n)); WA=np.diag(r()); WI=np.diag(r())
        N=Net(r(),r(),r(),r(),r(),r()*.5,WA,WI,p=.3*rng.random(n)); N.WA=np.diag(np.diag(WA)); N.WI=np.diag(np.diag(WI))
        for i,R in enumerate(Rs):
            if R==0: N.WA[i,i]=N.WI[i,i]=0
            else: scale(N,i,R)
        for i,j in links: N.WI[i,j]=rng.uniform(.2,1); N.WA[i,j]=rng.uniform(.2,1)
        if ey0 is not None: N.ey=np.array(ey0,float); N.WI[:,np.array(ey0)>0]=0
        u0=rng.dirichlet([1]*4,n).T.ravel(); a,y=u0[n:2*n],u0[2*n:3*n]
        for i in range(n):
            if i not in inf: u0[3*n+i]+=a[i]+y[i]; a[i]=y[i]=0
        s=solve_ivp(N.F,(0,T),u0,method='BDF',jac=N.jac,rtol=1e-8,atol=1e-18)
        alive=np.zeros(n,bool); f=np.zeros(n); E=np.zeros((4,n))
        for i in range(n):                          # parts are single cities, numbered from upstream to downstream
            f0=N.h[i]+N.WA[i,:i]@E[1,:i]+N.WI[i,:i]@E[2,:i]; seeded=i in inf or any(alive[j] and N.WI[i,j]+N.WA[i,j]>0 for j in range(i)); alive[i]=seeded
            g=1. if (seeded and Rs[i]>1) or f0>0 else 0.
            for _ in range(200000):
                f[i]=g; x,aa,yy=N.x_of_f(f); g1=f0+N.WA[i,i]*aa[i]+N.WI[i,i]*yy[i]
                if abs(g1-g)<1e-15*(g+1e-300) or g1<1e-14: break
                g=g1
            g1=0 if g1<1e-14 else g1; f[i]=g1; x,aa,yy=N.x_of_f(f); E[:,i]=[x[i],aa[i],yy[i],1-x[i]-aa[i]-yy[i]]
        worst=max(worst,abs(s.y[:,-1]-E.ravel()).max()); zero.append((E[1]>1e-13).astype(int).tolist())
    print(f"{name:58s} worst distance to the predicted equilibrium {worst:.1e} at t = {T:.0e}  {'ok' if worst<tol else 'NOT REACHED'}  infected parts {zero[0]}",flush=True)
K=[0]
def case(*a,**k):
    if K[0]==int(sys.argv[1]): run(*a,**k)
    K[0]+=1
case('R0 = 0.7 -> 2',[.7,2],[(1,0)],{0},3e4,1e-8)
case('R0 = 1 exactly, infected -> 2 (not hyperbolic)',[1,2],[(1,0)],{0},1e7,1e-5,C=6)
case('R0 = 1 exactly, infected -> R0 = 1 exactly',[1,1],[(1,0)],{0,1},1e7,1e-2,C=6)
case('R0 = 3, never infected -> 2, infected',[3,2],[(1,0)],{1},300,1e-6)
case('R0 = 2 -> no infection inside -> 0.5',[2,0,.5],[(1,0),(2,1)],{0},3e4,1e-8)
case('R0 = 2, nobody infected anywhere',[2,2],[(1,0)],set(),300,1e-6)
case('0.8 -> 1 -> 1.5 -> 0.6',[.8,1,1.5,.6],[(1,0),(2,1),(3,2)],{0},1e7,1e-5,C=6)
case('arrivals in a stage that infects nobody, R0 = 0.7 -> 2',[.7,2],[(1,0)],{1},3e4,1e-8,ey0=[.2,0])
