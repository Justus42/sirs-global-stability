
"""Exact check (rational arithmetic only, standard library) of unstable coexistence equilibria
of the two-variant SIRS city network with full cross-immunity.
x_i = 1-u_i-v_i-p_i-q_i
u' = x*(W u) - g1 u,  v' = x*(M v) - g2 v,  p' = g1 u - d1 p,  q' = g2 v - d2 q
Everything is a Fraction. Instability is certified by the Routh array (sign changes in the first column =
number of roots with positive real part, valid when no zero appears in the first column)."""
from fractions import Fraction as F
import itertools

def jacobian(W,M,g1,g2,d1,d2,u,v):
    n=len(u); x=[1-u[i]-v[i]-g1[i]*u[i]/d1[i]-g2[i]*v[i]/d2[i] for i in range(n)]
    fu=[sum(W[i][j]*u[j] for j in range(n)) for i in range(n)]
    fv=[sum(M[i][j]*v[j] for j in range(n)) for i in range(n)]
    res=[x[i]*fu[i]-g1[i]*u[i] for i in range(n)]+[x[i]*fv[i]-g2[i]*v[i] for i in range(n)]
    J=[[F(0)]*(4*n) for _ in range(4*n)]
    for i in range(n):
        for j in range(n):
            J[i][j]+=x[i]*W[i][j]; J[n+i][n+j]+=x[i]*M[i][j]
        for b in range(4):
            J[i][b*n+i]-=fu[i]; J[n+i][b*n+i]-=fv[i]
        J[i][i]-=g1[i]; J[n+i][n+i]-=g2[i]
        J[2*n+i][i]+=g1[i]; J[2*n+i][2*n+i]-=d1[i]
        J[3*n+i][n+i]+=g2[i]; J[3*n+i][3*n+i]-=d2[i]
    return x,res,J

def charpoly(A):                       # Faddeev-LeVerrier, exact
    n=len(A); c=[F(1)]; B=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    for k in range(1,n+1):
        AB=[[sum(A[i][l]*B[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        ck=-sum(AB[i][i] for i in range(n))/k; c.append(ck)
        B=[[AB[i][j]+(ck if i==j else 0) for j in range(n)] for i in range(n)]
    assert all(z==0 for r in B for z in r)   # Cayley-Hamilton
    return c

def routh(c):
    a=[list(c[0::2]),list(c[1::2])]; m=len(a[0]); a[1]+= [F(0)]*(m-len(a[1]))
    for _ in range(len(c)-2):
        p,q=a[-2],a[-1]
        if q[0]==0: raise ZeroDivisionError('zero in first column')
        a.append([(q[0]*p[k+1]-p[0]*q[k+1])/q[0] if k+1<m else F(0) for k in range(m)])
    col=[r[0] for r in a]
    if any(z==0 for z in col): raise ZeroDivisionError('zero in first column')
    return sum(1 for s,t in zip(col,col[1:]) if s*t<0)

def sis_unstable(W,M,g1,g2,d1,d2,u,v): # same equilibrium in the pure SIS system (scaled shares, unit recovery)
    n=len(u); D1=[1/(1+g1[i]/d1[i]) for i in range(n)]; D2=[1/(1+g2[i]/d2[i]) for i in range(n)]
    U=[u[i]/D1[i] for i in range(n)]; V=[v[i]/D2[i] for i in range(n)]; x=[1-U[i]-V[i] for i in range(n)]
    J=[[F(0)]*(2*n) for _ in range(2*n)]
    for i in range(n):
        fu=sum(W[i][j]*u[j] for j in range(n))/(D1[i]*g1[i]); fv=sum(M[i][j]*v[j] for j in range(n))/(D2[i]*g2[i])
        for j in range(n):
            J[i][j]+=x[i]*W[i][j]*D1[j]/(D1[i]*g1[i]); J[n+i][n+j]+=x[i]*M[i][j]*D2[j]/(D2[i]*g2[i])
        J[i][i]-=1+fu; J[i][n+i]-=fu; J[n+i][n+i]-=1+fv; J[n+i][i]-=fv
    return routh(charpoly(J))

def report(name,W,M,g1,g2,d1,d2,u,v):
    x,res,J=jacobian(W,M,g1,g2,d1,d2,u,v)
    assert all(r==0 for r in res) and all(z>0 for z in x+u+v), name
    k=routh(charpoly(J)); ks=sis_unstable(W,M,g1,g2,d1,d2,u,v)
    print(f'{name}: exact equilibrium ok; roots with positive real part: with waning immunity {k}, without immunity {ks}')
    return k,ks
