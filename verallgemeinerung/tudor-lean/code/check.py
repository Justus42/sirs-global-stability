"""Check of the two examples in lean/SIRS/AgeGroups/Statement.lean against Tudor's equations (2.3) and (2.4).

The contacts are read from the Lean file. Balance, equilibria and signs of det(t - A) are exact fractions;
eigenvalues (marked ~) are floating point and only a hint.
Usage: python3 check.py
"""
import re
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
def F(P,s):  # (2.4) literally
    N,eta,rho,mu,th,ga,ep,phi,L=P;n=len(N);S,I=s;dS=[];dI=[]
    for i in range(n):
        f=sum(L[i][j]*N[j]/N[i]*I[j] for j in range(n))
        inS=(1-phi)/N[0]*sum(e*x for e,x in zip(eta,N)) if i==0 else rho[i-1]*N[i-1]/N[i]*S[i-1]
        inI=0 if i==0 else rho[i-1]*N[i-1]/N[i]*I[i-1]
        dS.append(-f*S[i]+inS-(rho[i]+mu[i]+th[i]+ep[i])*S[i]-ep[i]*I[i]+ep[i])
        dI.append(f*S[i]+inI-(rho[i]+mu[i]+ga[i])*I[i])
    return dS,dI
def pop(n):
    N=[Q(19,20)**i for i in range(n)]
    return [N,[1/sum(N)]*n,[Q(19,20)]*(n-1)+[Q(0)],[Q(1,20)]*(n-1)+[Q(1)],[Q(1,19)]*n,[Q(499)]*n,[Q(0)]*n,Q(1,20)]
def balance(P):
    N,eta,rho,mu=P[:4];assert sum(a*b for a,b in zip(eta,N))/N[0]==rho[0]+mu[0]
    for i in range(1,len(N)):assert rho[i-1]*N[i-1]/N[i]==rho[i]+mu[i]
def eq_from_q(n,qs):  # q_i = 1+theta+J_i
    s=Q(19,20);i=Q(0);S=[];I=[];J=[]
    for q in qs:
        j=q-Q(20,19);s=s/q;i=(i+j*s)/500;S.append(s);I.append(i);J.append(j)
    return S,I,J
def det(M):
    M=[r[:] for r in M];n=len(M);d=Q(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None:return Q(0)
        if p!=c:M[c],M[p]=M[p],M[c];d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c];M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return d
def report(P,eqs,name):
    print('==',name);balance(P);N,eta,rho,mu,th,ga,ep,phi,L=P;n=len(N)
    print('N',*N,'| eta',eta[0],'| rho',*rho,'| mu',*mu,'| theta',th[0],'| gamma',ga[0],'| phi',phi)
    for r in L:print('lam',*r,'  ~',[round(float(x),2) for x in r])
    assert all(x>0 for r in L for x in r)
    print('contact ratio max/min',float(max(map(max,L))/min(map(min,L))))
    S0=[];s=Q(19,20)
    for _ in range(n):s=s/Q(20,19);S0.append(s)
    assert F(P,(S0,[Q(0)]*n))==([0]*n,[0]*n)
    A=[[L[i][j]*N[j]/N[i]*S0[i]-(rho[i]+mu[i]+ga[i])*(i==j)+(rho[j]*N[j]/N[i] if j==i-1 else 0) for j in range(n)] for i in range(n)]
    print('S(A) ~',max(np.linalg.eigvals(np.array(A,float)).real), 'eigenvalues',np.round(np.linalg.eigvals(np.array(A,float)),1))
    for t in (0,50,100,200,300,400,1000):print(' sign det(t-A) at',t,1 if det([[Q(t)*(i==j)-A[i][j] for j in range(n)] for i in range(n)])>0 else -1,end=';')
    print()
    for S,I in eqs:
        assert F(P,(S,I))==([0]*n,[0]*n) and all(a>0 and b>0 and a+b<1 for a,b in zip(S,I))
        x=S+I;M=[[None]*(2*n) for _ in range(2*n)]
        for k in range(2*n):
            u=x[:];v=x[:];u[k]+=1;v[k]-=1;a=F(P,(u[:n],u[n:]));b=F(P,(v[:n],v[n:]));a=a[0]+a[1];b=b[0]+b[1]
            for i in range(2*n):M[i][k]=(a[i]-b[i])/2
        e=np.linalg.eigvals(np.array(M,float))
        print('S',*S,'\nI',*I,'\n  ~I%',[round(float(100*v),5) for v in I],'leading eigenvalues',np.round(sorted(e,key=lambda z:-z.real)[:3],4))
LEAN = Path(__file__).resolve().parents[3] / "lean/SIRS/AgeGroups/Statement.lean"
def contacts(name):
    text=LEAN.read_text();text=text[text.index("noncomputable def "+name):]
    text=text[text.index("lam := !["):];text=text[9:text.index("]]")+1]
    return [[Q(x.replace(" ","")) for x in r.split(",")] for r in re.findall(r"\[([^\]]*)\]",text)]
def ex4():
    eqs=[]
    for u in ([16,58,56,2],[54,22,39,13],[75,7,20,25]):   # new infections per group, in units of 1/150
        c=0;q=[]
        for v in u:c+=v;q.append(Q(20,19)*(1+Q(v,150-c)))
        eqs.append(eq_from_q(4,q)[:2])
    return pop(4)+[contacts("fourGroups")],eqs
def ex3():
    return pop(3)+[contacts("threeGroups")],[eq_from_q(3,[Q(5,4),Q(3,2),Q(5,4)])[:2]]
if __name__=='__main__':
    report(*ex4(),'four groups')
    report(*ex3(),'three groups')
