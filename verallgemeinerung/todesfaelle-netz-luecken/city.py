"""Inequality (1), written as  F = ln s + j/s - j - l h(s)' - U' >= 0, along exact solutions of the RAW city equations with random
switching infection pressure. Two kinds of cities: gamma = 0 (section 4) and fast waning with condition (F) (section 5).
usage: city.py seed cities [control]     controls: noS (drop the storage function), novacc (drop the vaccination part), badF (cities that violate (F))"""
import sys, numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(int(sys.argv[1])); want=int(sys.argv[2]); ctl=sys.argv[3] if len(sys.argv)>3 else ''
h=lambda q:q-1-np.log(q)
chi=lambda x:np.where(x>=1,x**-.5,1-.5*np.log(np.minimum(x,1)))
def draw(kind):
    while True:
        mu,nu,ka,al,ga,de,da,dy,eta=np.exp(rng.normal(0,2,9)); 
        if rng.random()<.4: eta=0.
        if rng.random()<.3: da=0.
        if rng.random()<.3: dy=0.
        if kind==0:
            ga=0.
            if rng.random()<.2: nu=0.
        rh,ro,eh=al+ka+da,ga+dy,de+eta; b=eh+nu; f1=2*eta*nu/(b+np.sqrt(max(b*b-4*eta*nu,0))); f2=b-f1
        if kind==0:
            w=eh+rh; disc=np.sqrt((eh-rh)**2+4*de*ka); l=(w+disc)/2; m=(eh*rh-de*ka)/l
            if f1<m*(1-1e-9): return mu,nu,ka,al,ga,de,da,dy,eta,f1,f2,(m-f1,None,l-f1),rh-f1,ro,eh-f1
        else:
            N=np.poly([-eh,-rh,-ro]); N[2]-=de*ka; N[3]-=de*(ka*ro+al*ga); L=np.sort(-np.roots(N).real)
            if not(ka*(rh-ro)>al*ga and ka*(eh-ro)>al*ga and f1<L[0]*(1-1e-9)): continue
            V=(f2-L[1])*(rh-L[0])*(ro-L[0])-(eh-L[1])*(L[1]-L[0])*(L[2]-L[0])
            if (V>=0)==(ctl!='badF'): return mu,nu,ka,al,ga,de,da,dy,eta,f1,f2,tuple(L-f1),rh-f1,ro-f1,eh-f1
worst=np.inf; neg=0; states=0; mp=np.inf
for c in range(want):
    kind=c%2 if ctl!='badF' else 1
    mu,nu,ka,al,ga,de,da,dy,eta,f1,f2,(l1,l2,l3),r1,r2,e=draw(kind); mt=mu+f1; E2=f2-f1
    A0=np.array([[mu+nu,0,0,-de],[0,mu+al+ka+da,0,0],[0,-al,mu+ga+dy,0],[-nu,-ka,-ga,mu+de+eta]]); A1=np.zeros((4,4)); A1[0,0]=1; A1[1,0]=-1
    F=np.exp(rng.normal(0,2)); st=np.linalg.solve(A0+F*A1,[1.,0,0,0]); J=F*st[0]; ell=st[0]/J
    if kind==0: c3=de*ka; nt=nu-f1; lam=[l1,l3]; b=[l1*(r1-l1)/(l3-l1),l3*(l3-r1)/(l3-l1)]; w=[nt*b[0],nt*b[1]]
    else:
        c3=(l3-r1)*(l3-r2); nt=E2-l2; B=lambda i,j,k:i*(r1-i)*(r2-i)/((j-i)*(k-i)); lam=[l1,l2,l3]; w=[nt*B(l1,l2,l3)-(e-l2)*l1,nt*B(l2,l1,l3),nt*B(l3,l1,l2)]
    m,l,k=l1,l3,ell*c3; be=l/k if k<=l else (l+m-l*m/k)/k; q=max(1,be); d=1+be
    # state: x,a,y,z (raw), filters X_i of s with rates lam_i+mt, constant 1
    n=4+len(lam); G0=np.zeros((n+1,n+1)); G0[:4,:4]=-A0; G0[0,-1]=1
    for i,g in enumerate(lam): G0[4+i,0]=(g+mt)/st[0]; G0[4+i,4+i]=-(g+mt)
    G1=np.zeros_like(G0); G1[:4,:4]=-A1
    u=np.r_[st,np.ones(len(lam)),1.]; rate=[mu,l+mt,m+mt,E2+mt]; H=8/min(m+mt,mu)
    for _ in range(60): u=expm((G0+G1*F*np.exp(rng.normal(0,2)))*H/20)@u          # forget the start
    fast=1/max(rate)
    for _ in range(120):
        f=F*np.exp(rng.normal(0,3)*rng.random()); T=np.exp(rng.uniform(np.log(fast*.03),np.log(1/min(mu,m+mt)*3))); P=expm((G0+G1*f)*T/4)
        for _ in range(4):
            u=P@u; du=(G0+G1*f)@u; s=u[0]/st[0]; ds=du[0]/st[0]; j=f*u[0]/J; X=u[4:-1]; dX=du[4:-1]; Xm,Xl=X[0],X[-1]
            Ym,Yl=(m*Xm+mt)/(m+mt),(l*Xl+mt)/(l+mt); xi=1+k*(Ym-Yl)/(l-m); M=(l*Yl-m*Ym)/(l-m)+be*xi; Bq=s-M+be*xi
            om=(1-chi(xi)**2)/q; W=d/M-1
            dS=-(om*Bq+W*(Bq/q-(xi-1))+mt*om*(xi-1)/k+mt*k/(l*m)*(M-d)**2/M)
            dV=ell*sum(wi/(g+mt)**2*(1-1/x)*dx for wi,g,x,dx in zip(w,[g for g in lam],X,dX))
            terms=np.array([np.log(s),j/s,-j,-ell*(1-1/s)*ds,0 if ctl=='noS' else -dS,0 if ctl=='novacc' else -dV]); v=terms.sum(); sc=np.abs(terms).sum()+1
            states+=1; mp=min(mp,xi,M/s-1)
            if v/sc<-1e-8: neg+=1
            worst=min(worst,v/sc)
print(f'{ctl or "theorem":8} cities {want} states {states}: negative {neg}, smallest scaled value {worst:.2e}, smallest of xi and M/s-1: {mp:.2e}')
