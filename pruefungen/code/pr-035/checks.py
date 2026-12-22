"""Usage: python3 checks.py mp | sim | local | chain

mp: step 3 of the proof with 60 digits, q = theta.  sim: orbits from boundary starts, R0 > 1, = 1, < 1.
local: Jacobian spectrum and Re S >= 0 in part C.  chain: SIRS with m immune stages, where the claim must fail."""
import sys, numpy as np
part=sys.argv[1]; rng=np.random.default_rng(7)
if part=='mp':      # small deviations and boundary cases
    from mpmath import mp, mpf, log, exp; mp.dps=60; import random; random.seed(3)
    h=lambda r:r-1-log(r); mn=mpf(10); sch=mpf(10); N=60000
    for t in range(N):
        g=[exp(mpf(random.gauss(0,random.choice([1,4,12])))) for _ in range(4)]; S=sum(g); xs,as_,ys,zs=[v/S for v in g]
        sg=random.choice([1e-6,1e-3,.1,1,4,12]); w=[v*exp(mpf(random.gauss(0,sg))) for v in (xs,as_,ys,zs)]; S=sum(w); x,a,y,z=[v/S for v in w]
        M=as_+ys; p=random.choice([0,random.random(),1-10**random.uniform(-6,0)])*as_/M; th=as_/M-p; q=th
        s,e,v,u=x/xs,a/as_,y/ys,z/zs; r,ta=e/v,v/u
        pos=q*h(r)+(1-x)*(h(u/s)+h(1/u))+x*h(1/s); st=th*M*(r-1)*(ta-1); R=(pos-st)/(pos+abs(st)); mn=min(mn,R)
        gg=(1-x)/u+x/s-1; assert abs(gg-(as_*(r*ta-1)+ys*(ta-1)))<mpf(10)**-30*(1+abs(gg))
        if (r-1)*(ta-1)>0:  # the intermediate bounds of step 3 one by one
            if r<1: assert -gg>=M*(1-ta) and -gg<1 and st<=th*(-gg)*(1-r)*(1+mpf(10)**-40)
            else:
                T=r-1; psi=th*T/(1+th*T); assert st<=gg*psi*(1+mpf(10)**-40); A=log(1+th*T)-psi
                assert h(1+gg)-psi*gg>=-A-mpf(10)**-45 and q*(T-log(1+T))-A>=-mpf(10)**-45
    print('mp: smallest R/sum|terms| at q=theta in',N,'cases:',mp.nstr(mn,5),'; all intermediate bounds hold')
if part in('sim','local'):
    from scipy.integrate import solve_ivp; import attack; from attack import network
    np.seterr(all='ignore'); rng=attack.rng=np.random.default_rng(11)
if part=='local':
    mx=-9; mnS=9
    for _ in range(4000):
        n=rng.integers(1,6); g=network('C',n,bool(rng.random()<.3)); I=np.eye(n); d=np.diag
        f=g['WA']@g['a']+g['WI']@g['y']; X=d(g['x'])
        J=np.block([[X@g['WA']-d(g['r'])-d(f),X@g['WI']-d(f),-d(f)],[d(g['al']),-d(g['ga']+g['mu']),0*I],[d(g['ka']),d(g['ga']),-d(g['de']+g['mu'])]])
        w=np.linalg.eigvals(J); mx=max(mx,(w.real/np.abs(w)).max())
        l=1j*10**rng.uniform(-4,4,n)+10**rng.uniform(-6,3,n)*(rng.random()<.5); G,D_=g['ga']+g['mu'],g['de']+g['mu']
        S=g['al']/(l+G)+g['ka']/(l+D_)+g['al']*g['ga']/((l+G)*(l+D_)); mnS=min(mnS,(S.real/np.abs(S)).min())
    print(f'local C, 4000 networks: max Re/|lambda| = {mx:.2e}, min Re S/|S| = {mnS:.2e}')
if part=='sim':
    # one infected city, everybody else fully susceptible or fully immune
    def field(g,fac):
        n=len(g['x']); WA,WI=g['WA']*fac,g['WI']*fac
        def F(t,s):
            x,a,y,z=s.reshape(4,n); f=WA@a+WI@y
            if g['mod']=='A': return np.concatenate([g['mu']*(1-x)+g['de']*z-x*f,0*a,x*f-(g['ga']+g['mu'])*y,g['ga']*y-(g['de']+g['mu'])*z])
            return np.concatenate([g['mu']*(1-x)+g['de']*z-x*f,x*f-g['r']*a,g['al']*a-(g['ga']+g['mu'])*y,g['ka']*a+g['ga']*y-(g['de']+g['mu'])*z])
        return F
    def r0(g):
        G=g['ga']+g['mu']; K=g['WI']/G if g['mod']=='A' else g['WA']/g['r']+g['WI']*g['al']/(g['r']*G)
        return max(abs(np.linalg.eigvals(K)))
    for mod,K in (('A',True),('B',True),('C',True),('C',False)):
        bad=0; mxd=0; k1=0; N=0; ext=0; minR=9
        while N<60:
            g=network(mod,rng.integers(1,4),K)
            rates=np.concatenate([g['ga'],g['de'],g['al'] if mod!='A' else g['ga'],g['x'],g['y']]); 
            if rates.min()<1e-2 or rates.max()>1e2: continue
            N+=1; n=len(g['x']); R=r0(g); minR=min(minR,R); st=np.zeros((4,n)); zi=rng.random(n)<.5; st[0]=~zi; st[3]=zi
            i=rng.integers(n); e=10**rng.uniform(-9,0); st[:,i]*=1-e; st[2 if mod=='A' or rng.random()<.5 else 1,i]+=e
            J=lambda sk:solve_ivp(field(g,sk),(0,T),st.ravel(),method='LSODA',rtol=1e-9,atol=1e-14)
            T=1e5; s=J(1).y[:,-1].reshape(4,n); d_=np.abs(s-np.array([g['x'],g['a'],g['y'],g['z']])).max(); mxd=max(mxd,d_); bad+=d_>1e-5
            T=1e6; s=J(1/R).y[:,-1].reshape(4,n); k1=max(k1,s[1:3].max())
            T=1e5; s=J(.8/R).y[:,-1].reshape(4,n); ext=max(ext,s[1:3].max())
        print(f'sim {mod} (K)={K}: {N} networks, min R0={minR:.3f}; largest distance to the equilibrium {mxd:.1e} (>1e-5: {bad}); R0=1, t=1e6: max(a,y)={k1:.1e}; R0=0.8: {ext:.1e}',flush=True)
if part=='chain':   # m immune stages, one city, no births: gamma=1, mean immune time L, contact rate b
    from scipy.integrate import solve_ivp
    for m in (1,2,3,5,10,20):
        worst=-9
        for b in 10**np.linspace(.05,2,60):
            for L in 10**np.linspace(-1,3,60):
                x=1/b; y=(1-x)/(1+L); d=m/L; J=np.zeros((m+1,m+1)); # y,z1..zm ; x=1-sum
                J[0]=-b*y; J[0,0]=b*x-1-b*y; J[1,0]=1; J[1,1]=-d
                for k in range(2,m+1): J[k,k-1]=d; J[k,k]=-d
                w=np.linalg.eigvals(J); worst=max(worst,(w.real/np.abs(w)).max())
        print(f'chain m={m}: largest Re/|lambda| = {worst:+.3f}')
    # V with one G per immune stage, or with G of all immune: is V' > 0 somewhere?
    for m in (2,20):
        b,L=3.,10.; x0=1/b; y0=(1-x0)/(1+L); d=m/L; best=[-9,-9]
        for _ in range(200000//m):
            e0=np.array([x0,y0]+[y0/d]*m); s=e0*np.exp(rng.normal(size=m+2)*.3); s/=s.sum(); x,y,z=s[0],s[1],s[2:]
            dx=d*z[-1]-b*x*y; dy=b*x*y-y; dz=np.concatenate([[y],d*z[:-1]])-d*z
            v1=(1-x0/x)*dx+(1-y0/y)*dy+y0*(1-(y0/d)/z)@dz/1; Z=z.sum(); v2=(1-x0/x)*dx+(1-y0/y)*dy+y0*(1-(y0*L)/Z)*dz.sum(); best=[max(best[0],v1),max(best[1],v2)]
        print(f'chain m={m}: largest V\' (one G per stage) {best[0]:.2e}, (G of the sum) {best[1]:.2e}')
