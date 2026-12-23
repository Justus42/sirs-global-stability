"""The proof scheme of BEWEIS.md for kappa < gamma, delta > 0, in convenient units (r*ga = m, 1-ka = B > 0).

Random check, not a proof: E0 <= 0 and E1 <= 0 for random rates and states (floating point).
Usage: python3 scheme.py SEED [control]
With "control", psi = 0 is used for every R0 where the scheme allows it only for small R0. The check
has to report violations then.
"""
import numpy as np, sys, collections
CONTROL='control' in sys.argv[2:]
def ph(g): return (2*g+1)/(g+1)**2
def pick(m,ka,de,nu,ga,P):
    al=m-ga;r=al+ka;A=nu+de;B=1-ka;h=A/(1+de);ell=1/(h*P);D1=m+ka+de;D0=m*(1+de);f=m-B
    G=np.sqrt(1+P)
    if nu>=1:
        A0=nu*(1+de)/A
        if A0>=G+.5: return 'U',dict(C=0.)
        e=(de*B/nu)/(A+m);y=de*ka+nu*m*e;a=A0/P;b=(A*y/(de*de+y))/(h*P)
        if P<=1: return 'low',dict(e=e,y=y,C=0.,a=a,b=b,lam=1.)
        return 'high',dict(e=e,y=y,C=0.,a=a,b=b,Lam=2/(1+a))
    x=m*(1-nu);b2=de*(x+A*B)**2/(A*(x*f+A*B*D1));d=max(0,b2-1);T=r*(1+de)/A
    if d==0: return ('nlow' if P<=1 else 'nhigh'),dict(d=0.,a=1/P,b=0.,Lam=P if P<=1 else 2/(1+1/P))
    if CONTROL or P<=1 or (P<=7/6 and T<=12) or (P<=4/3 and T<=6): return 'zero',dict(d=d)
    dd=.5 if P>4/3 else 4/9 if P>7/6 else 7/18
    assert d<=dd+1e-9,(d,dd,T,P)
    d=dd
    return 'nd',dict(d=d,a=1/P,b=-d/P,Lam=1/((1+1/P)*(1-d/P)))
def psi_of(kind,q,s,P):
    u=s-1
    if kind=='U': return u
    if kind=='zero': return 0*u
    if kind=='low': Lam=(1+q['y']/q['de']**2)/q['a']
    else: Lam=q['Lam']
    p=np.maximum(u/s,Lam*((q['a']+q['b'])*u-2))
    if kind in('low','nlow'): p=u/np.maximum(s,1)
    return p
def run(seed,n=4000):
    rng=np.random.default_rng(seed);cnt=collections.Counter();worst={}
    for i in range(n):
        ka=rng.choice([0,rng.uniform(),np.exp(-rng.exponential()*3),1-np.exp(-rng.exponential()*3)]);
        if ka>=1: ka=.5
        L=rng.choice([1,3,7]); r=1+np.exp(rng.uniform(-L,L));al=r-ka;ga=al/(r-1);m=al+ga;de=np.exp(rng.uniform(-L,L));P=np.exp(rng.uniform(-L,L)) if rng.random()<.7 else np.exp(rng.uniform(-.3,1.5))
        nu=1+np.exp(rng.uniform(-L,L)) if rng.random()<.5 else rng.choice([rng.uniform(),np.exp(-rng.exponential()*5)])
        kind,q=pick(m,ka,de,nu,ga,P); q['de']=de;cnt[kind]+=1
        A=nu+de;B=1-ka;h=A/(1+de);ell=1/(h*P);D1=m+ka+de;D0=m*(1+de);k=nu-ka;R=1+P;ys=al/m;as_=ga/m
        # sample states
        N=4000
        s=np.concatenate([np.exp(rng.uniform(-8,0,N)),1+P*np.exp(rng.uniform(-6,0,N)),np.clip(1+rng.normal(size=N)*np.exp(rng.uniform(-8,0,N)),1e-9,R)]);N=len(s)
        u=s-1;x=ell*u
        # free states: choose M,rho ; no z>=0 restriction
        M=np.where(rng.random(N)<.5,np.exp(rng.uniform(-6,6,N)),1+rng.normal(size=N)*np.exp(rng.uniform(-8,-1,N)));M=np.abs(M)
        rho=np.where(rng.random(N)<.5,np.exp(rng.uniform(-6,6,N)),np.where(rng.random(N)<.5,1/np.sqrt(s),1.)*np.exp(rng.normal(size=N)*np.exp(rng.uniform(-6,0,N))))
        e=M/(as_+ys*rho);v=rho*e;eh=e-1;vh=v-1;Mh=M-1;z=-x-Mh;Dt=A*x+de*Mh;Y=1-Dt
        # xi coordinates only for -S' bounds: xi',xi from (z,vh); use generic formula of S' where possible
        psi=psi_of(kind,q,s,P); g=np.sqrt(s)
        if kind in('U','low','high'):
            C=q['C'];e_=(de*B/nu-C)/(A+m);y=de*ka+nu*m*e_;be=C+e_*(nu-1)
            sg=de/nu;b_=be+e_*B
            Sp=(sg*z+e_*vh)*(Dt+ka*Mh+B*vh)+(e_*m*z+b_*vh)*(Mh-vh)
            form=-(1/nu)*(Dt-nu*x)*(Dt+(y/de**2)*(Dt-A*x))-C*x*vh-be*vh**2
            assert np.allclose(Sp,form,rtol=1e-6,atol=1e-6*np.max(abs(Sp))),(kind,Sp[:3],form[:3])
            sc=1/ell if kind!='high' else q['Lam']/(1+y/de**2)*nu
            S0p=S1p=sc*Sp
        elif kind=='zero':
            T=r*(1+de)/A;GG=1+(r-nu)/ga;tau=T/P;y1=GG-1;X=1+T-GG
            assert X>1,(X,)
            W=tau*u+eh+y1*vh
            S1p=-(1/tau)*(W*W/X-(1-(T-GG)/X)*W*vh+GG*vh**2)-u*vh   # sum
            det=k*(-m*A)-m*m*(1-nu); xi1=(z*(-m*A)-vh*(-m*(1-nu)))/det; xi0=(k*vh+m*z)/det; xi2=x-D1*xi1-D0*xi0
            c2=nu*(r+de)+de*(ka+de)+ga*ka+m*(ga-1)
            S0p=-u*eh-(r/ell)*(xi2**2+c2*xi1**2+ga*A*D0*xi0**2)
        else:
            Sp=-(Dt-h*x)*(Dt+q['d']*h*x); S0p=S1p=q['Lam']*Sp
        E0=e*(u-s*psi)-u+psi*Y+S0p
        E1=v*(u-s*psi)+2-s*rho-1/rho+psi*Y+S1p
        sc=1+abs(u)+abs(psi*Y)+abs(S1p)+s*rho+1/rho+v*abs(u-s*psi)
        w=max((E0/sc).max(),(E1/sc).max()); 
        if w>worst.get(kind,(-9,))[0]: worst[kind]=(w,(E0/sc).max(),(E1/sc).max(),dict(m=m,ka=ka,de=de,nu=nu,P=P))
    return cnt,worst
if __name__=='__main__':
    from multiprocessing import Pool
    with Pool(4) as po: R=po.map(run,range(int(sys.argv[1]),int(sys.argv[1])+8))
    cnt=sum((r[0] for r in R),collections.Counter());print(cnt)
    top=max(r[1][k][0] for r in R for k in r[1])
    for k in sorted(cnt): print(k,'largest value %.1e'%max(r[1][k][0] for r in R if k in r[1]))
    print('VIOLATED' if top>1e-9 else 'no violation')
