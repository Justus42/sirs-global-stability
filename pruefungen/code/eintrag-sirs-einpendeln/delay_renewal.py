# Section 9: is a model with delay, started with population B/mu, the caution model of the entry in other units?
# Left: S, I, R with infection beta*S*G(lagged I). Right: fractions y, z with response g(F) = beta*G(N*F), F = lagged y.
# Output: largest difference between both, then I and S at the end. Euler steps, a hint and not a proof.
from math import exp
def run(G,B=10,mu=.02,be=.05,ga=.077,de=.03,h=8.0,dt=.02,T=400,w=None):
    N=B/mu; n=int(h/dt); I=[20.]*(n+1); S=N-20.-50.; R=50.; Fs=[]
    ws=w(n) if w else None
    y,z=20/N,50/N; yh=[20/N]*(n+1)
    d=0
    for k in range(int(T/dt)):
        lagI=(sum(ws[j]*I[-1-j] for j in range(0,n+1,10)) if ws else I[-1-n]); infl=be*G(lagI)
        J=S*infl; S,I1,R=S+dt*(B-mu*S-J+de*R),I[-1]+dt*(J-(mu+ga)*I[-1]),R+dt*(ga*I[-1]-(mu+de)*R)
        I.append(I1)
        F=(sum(ws[j]*yh[-1-j] for j in range(0,n+1,10)) if ws else yh[-1-n])
        j=(1-y-z)*be*G(N*F); y,z=y+dt*(j-(ga+mu)*y),z+dt*(ga*y-(de+mu)*z); yh.append(y)
        d=max(d,abs(I1/N-y),abs(R/N-z))
    return d,I[-1],S
print('fixed delay, G=x/(1+.1x)   ',run(lambda x:x/(1+.1*x)))
print('fixed delay, G=1-exp(-x)   ',run(lambda x:1-exp(-x)))
def u(n):
    m=len(range(0,n+1,10)); return [1/m]*(n+1)
print('distributed delay, G=x*1e-2',run(lambda x:x*1e-2,w=u,T=200))
