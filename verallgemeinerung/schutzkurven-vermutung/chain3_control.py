"""Positive control for the one-city inequality m E[F/y] <= E[F]: three immune stages, gamma=400, F = c*y^(1-eps) on a lasting wave.
On any nonconstant periodic course with this F the inequality fails for sure, because y and y^(-eps) move in opposite directions.
Idea and parameters: reader of pull request 222. Also: min Re P^ for the two-jump curves of arXiv 2411.02146, eq. (13)."""
import numpy as np
from scipy.integrate import solve_ivp
g,c=400.,415.
def f(t,u,a):
    y=np.exp(u[0]); F=c*np.exp(a*u[0]); return [(1-y-u[1]-u[2]-u[3])*F/y-g,g*y-u[1],u[1]-u[2],u[2]-u[3],F/y,F,y]
for eps in (2e-5,):
    ev=lambda t,u,a:u[1]-u[2]
    ev.direction=1; o=dict(method='LSODA',rtol=1e-11,atol=1e-13,args=(1-eps,))
    s=solve_ivp(f,(0,800),[np.log(1e-3),.3,.3,.3,0,0,0],events=ev,**o); te,ue=s.t_events[0],s.y_events[0]; k=10
    A,B,m=(ue[-1]-ue[-1-k])[4:]/(te[-1]-te[-1-k]); i=s.t>te[-1-k]; q=s.y[0][i]
    print(f'eps {eps}: period {(te[-1]-te[-1-k])/k:.4f}, y from {np.exp(q.min()):.2e} to {np.exp(q.max()):.2e}, return error {np.abs(ue[-1]-ue[-1-k])[:4].max():.1e}, (E F - m E F/y)/E F = {(B-m*A)/B:.3e}')
w=np.linspace(1e-3,400,2000000)
for N in (2,4,6,8,20):          # T=1, stage rate N, weight 1 for the first half of the stages, 1/2 for the rest
    q=N/(N+1j*w); P=sum((1 if j<N/2 else .5)*q**(j+1)/N for j in range(N)).real; print(f'two-jump curve N={N}: min Re P^ = {P.min():.3e} at w = {w[P.argmin()]:.3g}')
