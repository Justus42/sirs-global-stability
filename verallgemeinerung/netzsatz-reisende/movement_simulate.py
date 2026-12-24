# independent check: simulate the ring in absolute numbers (S,I,R per city), n=20, realistic-ish rates
import numpy as np
from scipy.integrate import solve_ivp
def run(n,R,a,d,T,X0=None,tend=4000,same=False):
    b=R*(1+a*np.cos(2*np.pi*np.arange(n)/n)); M=n/T
    def f(t,u):
        S,I,Q=u.reshape(3,n); inf=b*S*I/(S+I+Q)
        mv=lambda v:M*(np.roll(v,1)-v)
        return np.r_[-inf+d*Q+mv(S), inf-I+mv(I), I-d*Q+mv(Q)]
    u0=np.r_[np.full(n,.6),np.full(n,.01),np.full(n,.39)] if X0 is None else X0
    s=solve_ivp(f,(0,tend),u0,method='LSODA',rtol=1e-9,atol=1e-12,t_eval=np.linspace(tend*.8,tend,4000))
    I=s.y[n:2*n]; tot=I.mean(0)
    print(f"n={n} R={R} a={a} d={d} T={T}: last 20%: city 1 infected min {I[0].min():.5f} max {I[0].max():.5f}; mean over cities min {tot.min():.5f} max {tot.max():.5f}; pop {s.y.reshape(3,n,-1).sum(0)[:, -1].min():.6f}")
run(20,2.68,.36,.0023,54.2)
run(10,2.68,.36,.0023,54.2)
run(20,2.68,0.,.0023,54.2)      # control: all cities equal -> must settle
run(20,2.68,.36,.0023,54.2/50)  # control: very fast movement -> must settle
