"""The one network (a single city) where both solvers of net.py broke down: other coordinates (x, ln a, y, z)."""
import numpy as np, warnings; warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
c=dict(mu=0.05894119260410349,al=2.1209335012462165,ka=0.5703480668475529,ga=1.013315106745014,de=2.735881334848364,Lam=1.4451063777844597)
c['r']=c['al']+c['ka']+5101.464408577973; c['rh']=c['ga']+95.17849702518232; c['e']=c['de']+0.3357960051964276     # deaths 5101 and 95, nu=0
x0,a0,y0,z0=7.553424565288544,1.95916526e-04,4.31711867e-06,3.70901828e-05; mu=c['mu']; r,rh,e=c['r']+mu,c['rh']+mu,c['e']+mu
def f(t,u):
    s,L,v,z=u; E=np.exp(min(L,300))       # s=x/x*, L=ln(a/a*), v=y/y*, z absolute; only the first stage infects here
    return [(c["Lam"]-mu*x0*s+c["de"]*z-s*E)/x0, r*(s-1), rh*(E-v), c["ka"]*a0*E+c["ga"]*y0*v-e*z]
u=[2.41437564,0.21444635,0.07534008,33.19673031]
for m,T in(('DOP853',300),('LSODA',300)):
    n=[0]
    def g(t,w):
        n[0]+=1
        if n[0]>3000000: raise TimeoutError
        return f(t,w)
    try:
        s=solve_ivp(g,(0,T),[u[0],np.log(u[1]),u[2],u[3]*z0],method=m,rtol=1e-9,atol=1e-11,max_step=.01); w=s.y[:,-1]
        print(m,s.success,'t',s.t[-1],'evaluations',n[0],'end: x/x*-1 %.1e, ln a/a* %.1e, y/y*-1 %.1e, z/z*-1 %.1e'%(w[0]-1,w[1],w[2]-1,w[3]/z0-1),'deepest ln(a/a*) %.1f'%s.y[1].min())
    except TimeoutError: print(m,'step limit')
