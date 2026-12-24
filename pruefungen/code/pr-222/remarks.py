"""Three side checks on the wording of the pull request."""
import numpy as np
from scipy.integrate import solve_ivp
# 1) 1/P^ = l+al+c(1-exp(-l u)), nu = c*delta_u >= 0, gives a decreasing curve that is NOT log-convex, so section 4 does not need log-convexity
a,c,u=1.,.3,.5; al=a-c; t=np.linspace(0,30,300001); P=np.zeros_like(t); term=1.
from math import factorial
for k in range(61):
    s=t-k*u; P+=np.where(s>=0,c**k*np.clip(s,0,None)**k/factorial(k)*np.exp(-a*np.clip(s,0,None)),0)
dP=np.diff(P); hz=-np.diff(np.log(P))/np.diff(t); w=np.linspace(0,300,300001)
Q=1/(1j*w+al+c*(1-np.exp(-1j*w*u))); print('1) alpha=.7, c=.3, u=.5: P(0)=%.3f, integral %.5f (1/alpha=%.5f), largest step of P %.2e (<0: decreasing), min Re P^ %.2e'%(P[0],np.trapezoid(P,t),1/al,dP.max(),Q.real.min()))
i=lambda s:int(round(s/(t[1]-t[0]))); print('   loss risk at t=0.25, 0.52, 0.95: %.4f, %.4f, %.4f (falls, then rises: not log-convex)'%(hz[i(.25)],hz[i(.52)],hz[i(.95)]))
# 2) two-step kernel of Nevermann and Gros, appendix A: which N violate Re P^ >= 0?
w=np.linspace(1e-3,200,400001)
for N in (2,4,6,8,20):
    q=1/(1+1j*w/N); print('2) two-step kernel N=%d (T=1): min Re P^ = %.2e'%(N,(sum(q**m*(1 if m<=N//2 else .5) for m in range(1,N+1))/N).real.min()))
def swing(N,T,be=2.):   # their model (14), start: few infections in a naive population
    r=N/T; c=np.where(np.arange(1,N+1)<=N//2,1,.5); A=r*(np.diag(np.ones(N-1),-1)-np.eye(N))
    s=solve_ivp(lambda t,u:np.r_[be*u[0]*(1-u[0]-c@u[1:])-u[0],A@u[1:]+np.r_[u[0],np.zeros(N-1)]],(0,60*T),np.r_[1e-4,np.zeros(N)],method='LSODA',rtol=1e-8,atol=1e-40,t_eval=np.linspace(55*T,60*T,4000)); return s.y[0].max()/s.y[0].min()
for N in (4,30): print('   simulated N=%d, y max/min at the end for T=10,20,40,100,300:'%N,['%.4g'%swing(N,T) for T in (10,20,40,100,300)])
# 3) "different people lose protection at different speed": class drawn anew at every recovery (model of the text) versus fixed groups of people
g,be,d,p=1.,3.,np.array([.02,1.]),np.array([.5,.5])
def new(t,u): y=u[0]; return np.r_[be*(1-u.sum())*y-g*y,g*p*y-d*u[1:]]
def fix(t,u): y,z=u[:2],u[2:]; return np.r_[be*(p-y-z)*y.sum()-g*y,g*y-d*z]
A=solve_ivp(new,(0,3000),[.01,0,0],method='LSODA',rtol=1e-10,atol=1e-14).y[:,-1]; B=solve_ivp(fix,(0,3000),[.005,.005,0,0],method='LSODA',rtol=1e-10,atol=1e-14).y[:,-1]
print('3) infected share at the end: class drawn anew %.5f, fixed groups %.5f; share of recoveries in the slow class: %.3f versus %.3f'%(A[0],B[0]+B[1],.5,B[0]/(B[0]+B[1])))
def nodes(t,u): y,z=u[:2],u[2:]; return np.r_[(1-y-z)*(be*np.outer(np.ones(2),p)@y)-g*y,g*y-d*z]
C=solve_ivp(nodes,(0,3000),[.01,.01,0,0],method='LSODA',rtol=1e-10,atol=1e-14).y[:,-1]; print('   fixed groups written as two "cities" with one class each, W_kl = beta p_l: %.5f (same as fixed groups)'%(p@C[:2]))
