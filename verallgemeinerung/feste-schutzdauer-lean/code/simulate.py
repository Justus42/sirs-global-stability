"""Start on the exact wave with a small disturbance, then solve the delay equation. Simulation, no proof."""
import numpy as np,sys
from scipy.special import ellipj,ellipk,ellipkinc,ellipeinc,ellipe
from scipy.optimize import brentq
ph,n,eps,T=float(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4])
def al(m):
    s,c=np.sin(ph),np.cos(ph);d=np.sqrt(1-m*s*s);return ellipkinc(ph,m)*(1-m*s**4)/(2*s*c*d)
def C(m):
    b=ellipkinc(ph,m);a=al(m);return a-a*a+b*(b-ellipeinc(ph,m))
m=brentq(C,0,1);b=ellipkinc(ph,m);K=ellipk(m);p=2*K/b;a=al(m);R=n*(p*a*a-2*b*(K-ellipe(m)));r=n*p-1
s,c,d,_=ellipj(b,m)
def U(t):
    x=ellipj(b*(t-.5),m)[0];y=ellipj(b*(t+.5),m)[0];return b/(2*s*c*d)*(1-m*s*s*x*x)*(1-m*s*s*y*y)
N=400;h=1/N;o=int(r*N)+3;tot=o+int(T*N)
t=(np.arange(o+1)-o)*h
J=np.zeros(tot+1);J[:o+1]=U(t)*U(t-1)/R*(1+eps*np.sin(3*t));P=np.zeros(tot+1);P[1:o+1]=np.cumsum((J[1:o+1]+J[:o])/2)*h
Rn=int(r*N);fr=r*N-Rn;Fs=np.zeros(tot+1);J=J.tolist();P=P.tolist()
for i in range(o+1,tot+1):
    g=J[i-1];L=P[i-Rn]*(1-fr)+P[i-Rn-1]*fr
    for _ in range(4):
        Pi=P[i-1]+h*(J[i-1]+g)/2;F=R*(Pi-P[i-N]);g=(1-Pi+L)*F
    J[i]=g;P[i]=Pi;Fs[i]=F
q=(tot-o)//5
print(f"n={n} r={r:.4f} R0={R:.4f} exact F {U(K/b):.3f}..{U(0.):.3f}; simulated in five equal parts of the time:",[f"{Fs[o+1+j*q:o+1+(j+1)*q].min():.3f}..{Fs[o+1+j*q:o+1+(j+1)*q].max():.3f}" for j in range(5)])
