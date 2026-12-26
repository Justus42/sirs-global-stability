# Equilibria of the model of Cai, Lei, Wang (2025), full equations (6): c, g1, g2, sigma, p constant, life span A, beta constant on [A1, A]. Computed, not proved.
import numpy as np
from scipy.integrate import solve_ivp, trapezoid
def Phi(F,g1,g2,s,p,A=70,A1=50):
    f=lambda a,x:[-F*x[0],F*x[0]-g1*x[1],g1*x[1]-s*F*x[2]+g2*x[3],s*F*x[2]-g2*x[3]]
    t=np.linspace(A1,A,401)
    z=solve_ivp(f,(0,A),[p,0,1-p,0],t_eval=t,method='LSODA',rtol=1e-10,atol=1e-14).y
    return trapezoid(z[1]+z[3],t)/F
g1,g2,s,p=2.,.02,.5,.9
Fs=np.geomspace(1e-6,3,60); v=np.array([Phi(F,g1,g2,s,p) for F in Fs])
q0=v[0]; print('Phi(0)=',q0,' max/Phi(0)=',v.max()/q0,'at F0=',Fs[v.argmax()])
for R0 in (.5,.8,.95):
    w=R0*v/q0-1; print('R0',R0,'equilibria with infection:',int((np.sign(w[1:])!=np.sign(w[:-1])).sum()), Fs[:-1][np.sign(w[1:])!=np.sign(w[:-1])])
