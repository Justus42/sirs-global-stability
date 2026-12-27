import numpy as np
from scipy.optimize import linprog
def run(zmax,nz,wmax,nw):
    z=np.linspace(0,zmax,nz+1); w=np.linspace(0,wmax,nw+1)[1:]
    A=-np.sin(np.outer(w,z))/w[:,None]
    r=linprog(z**2,A_ub=A,b_ub=np.zeros(nw),A_eq=np.vstack([np.ones_like(z),z]),b_eq=[1,1],method='highs')
    p=r.x; print(zmax,nz,wmax,nw,'E z^2',r.fun,'CV',np.sqrt(r.fun-1))
    i=p>1e-6; print(np.c_[z[i],p[i]][:25].round(4).tolist())
    y=r.ineqlin.marginals; j=abs(y)>1e-7; print('dual w',np.c_[w[j],-y[j]][:20].round(4).tolist(), r.eqlin.marginals)
run(6,300,40,800); run(6,600,80,1600); run(12,600,80,1600)
