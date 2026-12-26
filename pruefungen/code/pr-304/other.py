# any second stable rhythm (period 1..12 T) while eps*g/w<=2.85?  random (R0,T), 6 random starts each, compare the settled strobes
import numpy as np, sys
from numba import njit, prange
from step import per
@njit(parallel=True,cache=True)
def scan(eps,c,Rs,qs,U,F,keep,yr):
    n=len(Rs); m=U.shape[1]; o=np.empty((n,m,keep,2))
    for a in prange(n):
        R=Rs[a]; T=qs[a]*2*np.pi/np.sqrt(c*(R-1)); i=(1-1/R)/(1+c); N=int(max(200,80*qs[a],T*R*c*.35))
        for b in range(m):
            u,r=per(np.log(i)+U[a,b],min(.6,c*i*F[a,b]),R,c,eps,T,int(yr/T)+5,N)
            for k in range(keep):
                u,r=per(u,r,R,c,eps,T,1,N); o[a,b,k,0]=u;o[a,b,k,1]=r
    return o
if __name__=="__main__":
    g=np.random.default_rng(int(sys.argv[2])); tot=0
    for eps,K,yr in eval(sys.argv[1]):
        n=400; Rs=1+np.exp(g.uniform(np.log(.03),np.log(3),n)); qs=np.exp(g.uniform(np.log(.12),np.log(3.5),n))
        o=scan(eps,K/eps,Rs,qs,g.uniform(-5,2.5,(n,6)),np.exp(g.uniform(-2,.6,(n,6))),12,yr)
        bad=~np.isfinite(o).all(axis=(1,2,3)); o=np.nan_to_num(o)
        sub=np.abs(o-o[:,:,-1:]).max(axis=(1,2,3))>1e-2          # not annual (or not settled)
        two=(np.abs(o[:,:,-1]-o[:,:1,-1]).max(axis=(1,2))>1e-2)&~sub
        print(f"eps={eps} eps*g/w={K}: {n} sets, breakdown {bad.sum()}, not annual {sub.sum()}, two annual waves {two.sum()}",[(round(Rs[k],3),round(qs[k],3)) for k in np.where((two|sub)&~bad)[0][:6]],flush=True)
