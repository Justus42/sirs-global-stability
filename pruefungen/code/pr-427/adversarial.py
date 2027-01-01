"""Floating point search for violations (hint only), written without the author's programs.
A  smallest scaled value of F from (3) under (4), variables beta, Y, q, h, u, true logarithm
B  smallest scaled value of R = ln s - u(1-1/s) - N, N from its definition (1), mixtures of 2 to 5 groups,
   1/gamma scaled so that the longest group is at or below the limit (tau/T-1)X <= K.   Controls: K = 25, kappa = 1."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(427); sg=lambda x:1/(1+np.exp(-np.clip(x,-50,50))); W=3/20
def F(p,K=9.,w=W):
    X=K*sg(p[0]); be=X*sg(p[1]); Y=X-be; u=np.exp(np.clip(p[2],-25,8)); hi=min((K+Y)*u-Y,0+X+1-1e-15+0)  # h <= (Y+K)u - Y
    # c = beta-q-h >= 0, q > -1, q <= X: h in [-Y, hi], q in (-1, min(X, beta-h)]
    hi=min(hi,be+1); 
    if hi<=-Y: return 9.
    h=-Y+(hi+Y)*sg(p[3]); qm=min(X,be-h); q=-1+(qm+1)*sg(p[4]); s=(qm+1)*sg(p[4]); c=max(be-q-h,0); i=1-u
    if not s>1e-200 or Y<=0: return 9.
    kap=3/(3+be); v=u*q*q/s-(q-np.log(s))+w*c*i*i/u+(kap-w)*be*i*i+(1-kap)*i*(h+q)+h*h/Y
    d=q*q+be*i*i+h*h/Y
    return v*(1+d)/d if d>1e-9 and np.isfinite(v) else 9.
def Rdef(p,n,K=9.,one=False):
    X=K*0+9*sg(p[0]); w=np.exp(p[1:1+n]-max(p[1:1+n])); w/=w.sum(); r=np.exp(-np.abs(p[1+n:1+2*n])); r/=r.max(); m=(w*r).sum(); lam=1+K/X
    lim=(lam-1)/(1-lam*m) if lam*m<1 else 1e6; M=min(lim,1e6)*sg(p[1+2*n]); g=r*M       # g = 1/gamma
    v=np.exp(np.clip(p[2+2*n],-40,6)); u=np.exp(np.clip(p[3+2*n:3+3*n],-30,6)); T=1+(w*g).sum(); be=X/T; G=(w*g*(u-1)).sum(); s=1+be*(1-v-G)
    if s<=1e-200 or s>1+X+1e-9: return 9.
    kap=1. if one else 3/(3+be); H=(kap-W)*(u-1)+W*(1-1/u); U=(w*u).sum()
    N=be*(w*H*(v-u)).sum()+be*(w*g*(u-1)*(v-u)).sum()-be*G*(v-U); d=(s-1)**2+be*(w*(1+g)*(u-1)**2).sum()
    R=np.log(s)-U*(1-1/s)-N; return R*(1+d)/d if d>1e-7 and np.isfinite(R) else 9.
def search(f,dim,n=40000,k=40):
    P=rng.normal(0,rng.choice([1,2.5,5],(n,1)),(n,dim)); V=np.array([f(p) for p in P]); b=(9,None)
    for j in np.argsort(V)[:k]:
        r=minimize(f,P[j],method='Nelder-Mead',options=dict(maxiter=3000,xatol=1e-7,fatol=1e-10))
        if r.fun<b[0]: b=(r.fun,r.x)
    return b[0]
np.seterr(all='ignore')
print('A F: %.4f   control K=25: %.4f   control kappa_2=0: %.4f'%(search(F,5),search(lambda p:F(p,25.),5),search(lambda p:F(p,9.,0.),5)))
for n in (2,3,5): print('B %d groups: %.4f'%(n,search(lambda p:Rdef(p,n),3+3*n)),flush=True)
print('B controls: K=25 %.4f, kappa=1 %.4f'%(search(lambda p:Rdef(p,2,25.),9),search(lambda p:Rdef(p,2,9.,True),9)))
