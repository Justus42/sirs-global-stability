"""Second, separately written calculation: the raw model with 600 cities (2400 equations), forward in time, scipy Radau (order 5).
usage: forward.py tolerance steps [name]"""
import numpy as np, json, scipy.sparse as sp, sys, time
from scipy.integrate import solve_ivp
nm=sys.argv[3] if len(sys.argv)>3 else 'net'; N=json.load(open(nm+'.json')); d=np.load('state_'+nm+'.npz'); n=N['pairs']; tol=float(sys.argv[1]); turns=int(sys.argv[2]); T=float(d['T'])
rt={k:np.r_[np.full(n,N['M'][k]),np.full(n,N['C'][k])] for k in N['M']}
# city i<n: M_i, city n+i: C_i. W[M_i, C_{i-1}], W[C_i, M_i]
i=np.arange(n); W=sp.csr_matrix((np.r_[np.full(n,N['WMC']),np.full(n,N['WCM'])],(np.r_[i,n+i],np.r_[n+(i-1)%n,i])),shape=(2*n,2*n))
m=2*n; g=rt; r=g['al']+g['ka']+g['mu']+g['da']; rho=g['ga']+g['mu']+g['dy']; e=g['de']+g['mu']+g['eta']
def rhs(t,u):
    x,a,y,z=u.reshape(4,m); Jn=x*(W@a)
    return np.r_[g['mu']-(g['mu']+g['nu'])*x+g['de']*z-Jn, Jn-r*a, g['al']*a-rho*y, g['ka']*a+g['ga']*y+g['nu']*x-e*z]
D=sp.diags
def jac(t,u):
    x,a,y,z=u.reshape(4,m); f=W@a; XW=D(x)@W
    return sp.bmat([[D(-(g['mu']+g['nu'])-f),-XW,None,D(g['de'])],[D(f),XW-D(r),None,None],[None,D(g['al']),D(-rho),None],[D(g['nu']),D(g['ka']),D(g['ga']),D(-e)]],format='csc')
u0=np.r_[d['Mx'],d['Cx'],d['Ma'],d['Ca'],d['My'],d['Ca']*0+N['C']['al']*d['Ca']/1e4,d['Mz'],np.ones(n)]
at=np.maximum(np.abs(u0),1e-30)*tol*1e-2; at=np.where(u0==0,1e-12,at)
t0=time.time(); s=solve_ivp(rhs,(0,turns*T),u0,method='Radau',jac=jac,rtol=tol,atol=at,t_eval=np.unique(np.r_[np.arange(turns+1)])*T); print(s.message,'steps',s.nfev,round(time.time()-t0,1),'s')
A0=u0[m:m+n]; mean=A0.mean()
for k in sorted(set([1,2,5,turns])):
    if k<=turns:
        U=s.y[:,k].reshape(4,m); e1=[np.abs(U[q][s0:s0+n]/np.roll(u0.reshape(4,m)[q][s0:s0+n],k)-1).max() for q,s0 in((0,0),(1,0),(3,0),(0,n),(1,n))]
        print('after',k,'T: largest relative difference to the start shifted by',k,'pairs: x_M %.1e a_M %.1e z_M %.1e x_C %.1e a_C %.1e'%tuple(e1),' change without shift a_M %.2f'%np.abs(U[1][:n]/A0-1).max(),' a_M max/min %.1f'%(U[1][:n].max()/U[1][:n].min()))
