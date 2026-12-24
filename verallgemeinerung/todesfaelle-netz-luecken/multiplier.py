"""Is the wave of section 7b stable? Largest multipliers of one step T (moved back by one pair) in the slow model (8), rates of net.json.
Floating point. A multiplier above 1 means instability; the multiplier 1 belongs to the shift in time. Needs state_net.npz from wave.py."""
import json,numpy as np
from wave import equilibrium
N=json.load(open('net.json'));M=N['M'];d=np.load('state_net.npz');n=300;F=2.99941e6;c=.0103798
# a, b exactly from the fast equilibrium: L=F/K, n1, D in units of K (m from mu+eta*z/S)
K=M['ka']+M['al'];L=F/K;n1=M['nu']/K;D=M['de']/K;a=L/n1;b=(D+n1)/((D+1)*L)
s=equilibrium(M,F);m=M['mu']+M['eta']*s[3]/s.sum();print('a b m',a,b,m)
nn=(d['Mx']+d['Ma']+d['My']+d['Mz'])/s.sum();P=d['Cx']*(1e-6+c)/1e-6
g=lambda q:q*(1+b)/(q+b);k=lambda q:(1+a*q)*(1+b)/((1+a)*(q+b))
def rhs(u):
    x,p=np.exp(u[...,:n]),np.exp(u[...,n:]);ph=np.ones_like(x)
    for _ in range(12): ph=np.roll(p*x*g(ph),1,-1)
    return np.concatenate([m*(1/x-k(ph)),c*(1/p-x*g(ph))],-1)
def flow(u,T,st=60):
    h=T/st
    for _ in range(st):
        a1=rhs(u);a2=rhs(u+h/2*a1);a3=rhs(u+h/2*a2);a4=rhs(u+h*a3);u=u+h/6*(a1+2*a2+2*a3+a4)
    return u
R=lambda u:np.concatenate([np.roll(u[...,:n],-1,-1),np.roll(u[...,n:],-1,-1)],-1)   # undo the shift
u=np.r_[np.log(nn),np.log(P)];T=float(d['T']);e=1e-5;l=rhs(u);l/=np.abs(l).max();u0=u.copy()
for it in range(6):
    E=np.vstack([u+e*np.eye(2*n),u-e*np.eye(2*n)]);Y=R(flow(E,T));J=((Y[:2*n]-Y[2*n:])/(2*e)).T
    y=R(flow(u,T));r=y-u;f=R(rhs(flow(u,T)))
    A=np.block([[J-np.eye(2*n),f[:,None]],[l[None],np.zeros((1,1))]]);dx=np.linalg.solve(A,-np.r_[r,l@(u-u0)]);print('residual %.1e T %.8f'%(np.abs(r).max(),T));u=u+dx[:-1];T+=dx[-1]
w=np.linalg.eigvals(J);w=w[np.argsort(-abs(w))];print('largest multipliers',w[:4],'over 300 T: %.0f'%abs(w[0])**300)
