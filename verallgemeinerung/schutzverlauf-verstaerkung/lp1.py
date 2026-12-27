"""Pointwise certificate for (*), I~Exp(c), D nonincreasing hazard with values in [h,H], delta=1/E D.
Find kappa>0, g, phi (phi nonincreasing) : for 0<R<1, 0<S<=1-R, r in {hR,HR}:
 (1-rho/S) r + g(R)(c(1-S-R)-r) <= kappa(1-rho)ln(S/rho) + phi(R)(r-delta R)."""
import numpy as np, sys
from scipy.optimize import linprog
import scipy.sparse as sp
def test(c,d,h,H,rho,nR=80,nS=160):
    lr=np.linspace(-9,9,nR); R=1/(1+np.exp(-lr)); n=nR
    rows=[];rhs=[]
    for i,Ri in enumerate(R):
        S=(1-Ri)*np.concatenate([np.exp(-np.linspace(0,14,nS)),1-np.exp(-np.linspace(.01,9,nS//2))])
        for r in (h*Ri,H*Ri):
            # vars: g_i, phi_i, kappa, t ; constraint: a + g*A - kappa*K - phi*B + t*w <= 0
            A=c*(1-S-Ri)-r; K=(1-rho)*np.log(S/rho); a=(1-rho/S)*r; B=r-d*Ri
            sc=1/(1+abs(a)+abs(A))
            for j in range(len(S)): rows.append((i,A[j]*sc[j],-B*sc[j],-K[j]*sc[j])); rhs.append(-a[j]*sc[j])
    m=len(rows); ro=np.arange(m); i=np.array([x[0] for x in rows])
    M=sp.coo_matrix((np.concatenate([[x[1] for x in rows],[x[2] for x in rows],[x[3] for x in rows],-np.ones(m)]),
       (np.tile(ro,4),np.concatenate([i,n+i,np.full(m,2*n),np.full(m,2*n+1)]))),shape=(m,2*n+2)).tocsr()
    D=sp.coo_matrix((np.concatenate([np.ones(n-1),-np.ones(n-1)]),(np.tile(np.arange(n-1),2),np.concatenate([n+np.arange(1,n),n+np.arange(n-1)]))),shape=(n-1,2*n+2)).tocsr()
    cost=np.zeros(2*n+2); cost[-1]=1
    o=linprog(cost,A_ub=sp.vstack([M,D]),b_ub=np.concatenate([rhs,np.zeros(n-1)]),bounds=[(None,None)]*(2*n)+[(1e-6,None),(-1,None)],method='highs')
    return o.status,o.x[-1] if o.x is not None else None,o.x
if __name__=='__main__':
    # t = violation needed; <=0 (about 1e-6) means a certificate exists on the grid
    for (c,g1,g2,w) in ((1,.5,.5,1),(10,1,1,1),(1,1,.1,.5),(1,3,.1,.5),(10,1,.1,.5),(10,3,.1,.9),(50,10,.11,.9),(10,1,.02,.9)):
        d=1/(w/g1+(1-w)/g2); print((c,g1,g2,w),'delta %.3f'%d,*[f'rho={rho}: {test(c,d,g2,g1,rho)[1]:+.1e}' for rho in (.1,.5,.9)],flush=True)
