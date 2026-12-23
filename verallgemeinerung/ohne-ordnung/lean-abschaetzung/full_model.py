"""Full model (cities C with e = 1/eps instead of 1) on one step of the ring map: distance to the limit map and to its derivative (floating point).
usage: full_model.py EPS ...  (needs wave.npz)"""
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.sparse import coo_matrix
z=np.load('wave.npz'); q=z['q'];V0=z['V'];lam=float(z['lam']);n,m,c=200,39.9,.5694; i=np.arange(n);pr=(i-1)%n
w=np.r_[np.ones(n),np.full(n,.05)]
def run(eps,qs):
    F=1/(2*m*eps**2); k=1-2*m*eps**2
    def f(t,s):
        p,v,u,P,W,U=s.reshape(6,n); ph=W[pr]
        return np.r_[(1-p)/eps-F*(p*ph-1)+(F-1)*(u-1),(p*ph-v)/eps,(v-u)/eps,eps**2*(1-P)-(c+eps)*(P*v-1)+eps*(U-1),(P*v-W)/eps,(W-U)/eps]
    o=np.ones(n)
    def J(t,s):
        p,v,u,P,W,U=s.reshape(6,n); ph=W[pr]; r=[];
        def a(b,d,x,col=i): r.append((b*n+i,d*n+col,x*o))
        a(0,0,-1/eps-F*ph);a(0,4,-F*p,pr);a(0,2,F-1);a(1,0,ph/eps);a(1,4,p/eps,pr);a(1,1,-1/eps);a(2,1,1/eps);a(2,2,-1/eps)
        a(3,3,-eps**2-(c+eps)*v);a(3,1,-(c+eps)*P);a(3,5,eps);a(4,3,v/eps);a(4,1,P/eps);a(4,4,-1/eps);a(5,4,1/eps);a(5,5,-1/eps)
        R,C,X=(np.concatenate(t) for t in zip(*r)); return coo_matrix((X,(R,C)),(6*n,6*n)).tocsc()
    v=np.exp(qs[:n]);P=np.exp(qs[n:]); W=P*v; ph=W[pr]
    s0=np.r_[v/ph,v,v,P,W,W]
    s=solve_ivp(f,(0,lam/n),s0,method='Radau',jac=J,rtol=1e-9,atol=1e-11); y=s.y[:,-1].reshape(6,n)
    Z=(y[1]+2*m*eps*y[0]+k*y[2])/(1+k)
    return np.r_[np.log(Z),np.log(y[3])]
X0=q[np.r_[pr,n+pr]]          # the limit map only rotates the wave
rng=np.random.default_rng(1)
for eps in map(float,sys.argv[1:]):
    a=run(eps,q); D=[]
    for t in range(3):
        d=w*rng.choice([-1,1],2*n)*1e-3; b=run(eps,q+d); c0=run(eps,q-d); D.append(np.abs(((b-c0)/2-V0@d)/w).max()/1e-3)
    print('eps %.0e  |G_eps-G_0| %.1e (/eps %.0f)  derivative error in 3 directions %s'%(eps,np.abs((a-X0)/w).max(),np.abs((a-X0)/w).max()/eps,['%.1e'%x for x in D]),flush=True)
