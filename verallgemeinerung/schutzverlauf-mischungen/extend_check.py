"""Preliminary check for extending Satz 1 beyond R0 = 3. Floating point, hint only, not part of any proof.

New mean-zero function: N_k = k*beta*int ln u_g (v-u_g) dpi + beta*int (1/g)(u_g-1)(v-u_g) dpi - beta*G*(v-u), k = 1/(1+beta/5).
Part 1: R_k = ln s - u(1-1/s) - N_k equals the right-hand side (4k); R_k >= lower bound LB(beta, s, c, u); random mixtures.
Part 2: LB >= 0 on a grid refined around its smallest values, with Lambda used only through u >= (1+X-s-c)/(Lambda X - beta).
Part 3: one-variable form of Lemma 5. Controls: k = 1 and a larger Lambda must fail.
"""
import numpy as np
rng=np.random.default_rng(1)
a=lambda x:x-1-np.log(x); b=lambda x:x*np.log(x)-x+1
PAIRS=((4,5),(5,3.75),(7,2.75),(10,2))
def LB(X,be,s,c,u,eta):
    k=1/(1+eta*be); g=1-s+be-c
    return u*(s-1)**2/s-a(s)+k*(c*a(u)+be*b(u))+g*g/(X-be)+(1-k)*(c-be)*(u-1)
def part1(X,lam,n,eta=.2):
    K=4; w=rng.dirichlet(np.full(K,.5),n)+1e-12; w/=w.sum(1)[:,None]; ig=np.exp(rng.uniform(-8,6,(n,K)))
    u=np.exp(rng.normal(0,1,(n,1))*rng.choice([.1,1,3],(n,1))+rng.normal(0,1,(n,K))*rng.choice([.1,1,2],(n,1))); v=np.exp(rng.uniform(-9,2,n))
    T=1+(w*ig).sum(1); be=X/T; G=(w*ig*(u-1)).sum(1); U=(w*u).sum(1); s=1+be*(1-v-G)
    m=(1+ig.max(1)<=lam*T)&(s>1e-9)&(s<=1+X); w,ig,u,v,T,be,G,U,s=[q[m] for q in (w,ig,u,v,T,be,G,U,s)]; V=v[:,None]
    k=1/(1+eta*be); N=k*be*(w*np.log(u)*(V-u)).sum(1)+be*(w*ig*(u-1)*(V-u)).sum(1)-be*G*(v-U)
    R=np.log(s)-U*(1-1/s)-N
    R2=U*(s-1)**2/s-a(s)+k*be*(w*(V*a(u)+b(u))).sum(1)+be*(w*ig*(u-1)**2).sum(1)+(1-k)*be*(v-1)*(U-1)
    sc=1+abs(N)+U*(1+1/s); c=be*v
    return len(s),(abs(R-R2)/sc).max(),((R-LB(X,be,s,c,U,eta))/sc).min(),R.min(),((1+X-s-c)/(lam*X-be)/U).max()
def part2(X,lam,eta=.2,n=34,rounds=7):
    """multilevel grid: start with a full grid in logit/log coordinates, keep the worst cells, refine them"""
    lo=np.array([-9.,-14.,-14.,0.]); hi=np.array([9.,14.,np.log(3*X+3),9.])     # logit beta/X, logit s/(1+X), ln c, ln(u/umin)
    pts=np.stack(np.meshgrid(*[np.linspace(l,h,n) for l,h in zip(lo,hi)],indexing='ij'),-1).reshape(-1,4); h=(hi-lo)/(n-1); best=9.;arg=None
    sg=lambda z:1/(1+np.exp(-z))
    for r in range(rounds):
        be=X*sg(pts[:,0]); s=(1+X)*sg(pts[:,1]); c=np.exp(pts[:,2]); um=(1+X-s-c)/(lam*X-be); ok=um>0
        p=pts[ok]; be,s,c=be[ok],s[ok],c[ok]; u=um[ok]*np.exp(p[:,3]); g=1-s+be-c
        d=(s-1)**2+be*(u-1)**2+g*g/(X-be); q=LB(X,be,s,c,u,eta)*(1+d)/d; q[d<1e-10]=9
        i=np.argsort(q)[:3000]; 
        if q[i[0]]<best: best=q[i[0]];arg=(be[i[0]],s[i[0]],c[i[0]],u[i[0]])
        h=h/2; off=np.stack(np.meshgrid(*[[-1,0,1]]*4,indexing='ij'),-1).reshape(-1,4)*h
        pts=(p[i][:,None,:]+off).reshape(-1,4); pts[:,3]=np.maximum(pts[:,3],0)
    return best,tuple(float('%.3g'%t) for t in arg)
def lemma5(X,lam,n=400001,logn=0):
    """largest left/right of (b) where s L > d/Lambda; must be < 1"""
    s=np.r_[np.geomspace(1e-30,.5,n),1-np.geomspace(1e-3,.5,n)]; d=1-s; L=-np.log(s)
    if logn: t=s**(.5/logn); L=logn*(1-t)*(1+5*t)/(t*(2+t))      # an upper bound of -ln s
    m=s*L>d/lam; s,d,L=s[m],d[m],L[m]; r=4*s*(d-s*L)*(s+d/lam)/X
    return 9. if (r<=0).any() else ((s*L-d/lam)**2/r).max()
def worst_X(Xmax,lam,eta=.2):
    """smallest value of part2 over all X = 1/rho-1 in a grid from 2 to Xmax (below 2 Satz 1 applies)"""
    return min((part2(X,lam,eta)[0],round(float(X),3)) for X in np.linspace(2,Xmax,9))
def limit(X,eta=.2):
    lo,hi=1.001,12.
    if part2(X,lo,eta)[0]<0: return None
    for _ in range(11):
        m=(lo*hi)**.5; lo,hi=(m,hi) if part2(X,m,eta)[0]>0 else (lo,m)
    return round(lo,2)
if __name__=='__main__':
    print('PART 1 (mixtures of 4 groups): points, largest error of (4k), smallest R-LB, smallest R, largest umin/u (must be <=1)')
    for R0,lam in PAIRS: print(R0,lam,'%d  %.1e  %.1e  %.2e  %.4f'%part1(R0-1,lam,2000000))
    print('PART 2: smallest normalised LB, where (beta,s,c,u)')
    for R0,lam in PAIRS: print(R0,lam,*part2(R0-1,lam))
    print('the same, smallest over 9 values of X from 2 to R0-1, and where')
    for R0,lam in PAIRS: print(R0,lam,*worst_X(R0-1,lam))
    print('largest Lambda (bisection, None: fails at every Lambda > 1)')
    for R0 in (4,5,7,10): print(R0,limit(R0-1))
    for eta in (.16,.2): print(20,'k=1/(1+%g beta)'%eta,limit(19,eta))
    print('k = 1, Lambda = 1.5: R0 and smallest value')
    for R0 in (3.7,3.75,3.77,3.8): print(R0,'%.1e'%part2(R0-1,1.5,0)[0])
    print('controls, must be negative')
    for R0,lam,eta in ((4,5,0),(4,5.6,.2),(5,4.3,.2),(7,3.1,.2),(10,2.4,.2)): print(R0,lam,eta,*part2(R0-1,lam,eta))
    print('PART 3: one-variable form (b) of Lemma 5, largest left/right (must be < 1), exact and with -ln s replaced, n as given')
    for X,lam,n in ((2,8,1),(1,20,2),(.5,80,4),(.25,300,4)): print(X,lam,'%.3f'%lemma5(X,lam),'n=%d %.3f'%(n,lemma5(X,lam,logn=n)))
    for X,lam in ((2,9),(1,26),(.5,90)): print('control',X,lam,'%.3f'%lemma5(X,lam))
