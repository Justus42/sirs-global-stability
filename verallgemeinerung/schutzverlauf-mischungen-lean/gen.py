"""Writes lean/SIRS/MixedProtection/Poly.lean: the polynomial inequalities of ERWEITERUNG.md, with the margin 1/1000, in Bernstein form.

Lean checks every one of them, so nothing here has to be trusted. Needs only the standard library.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'schutzverlauf-mischungen'))
sys.dont_write_bytecode = True
from extended_check import *
def nn(B): return all(v>=0 for r in B for v in r)
def pv(p,bx,depth=6):
    m=p.matrix(); bx=tuple(map(F,bx)); B=bern(m,bx)
    if nn(B): return [bx]
    if depth==0 or min(B[0][0],B[0][-1],B[-1][0],B[-1][-1])<0: return None
    a,b,c,d=bx;e,f=(a+b)/2,(c+d)/2;opts=[]
    for S in ([(a,e,c,d),(e,b,c,d)],[(a,b,c,f),(a,b,f,d)]):
        if c==d and S[0][3]!=d: continue
        opts.append((sum(nn(bern(m,z)) for z in S),S))
    for _,S in sorted(opts,key=lambda o:-o[0])[:1]:
        L=[pv(p,z,depth-1) for z in S]
        if all(L): return L[0]+L[1]
def c2(lN,lD,e,w=F(3,20),K=9):
    q,b=x,x*y;r=q-b;s=1+q;n=3+b;A=5*r;Z=12+6*r
    M=q*q*n*Z**2-b*b*s*Z**2-(2*A*Z-A*A)*r*s*n+K*A*A*s*n
    return divide_x(4*(1-e)*(lN*s-q*lD)*s*n*Z**2*(b*(3-w*n)*Z**2+K*A*A*n)-lD*M*M)
def c3a(e,w=F(3,20),K=9):
    h=y*d;c=d-h
    return divide_1mx(4*(d*d+w*c*t*t)*(w*c+h*h*F(1,K))*(2+t)**2-((2*w*c+h*h*F(1,K)+c*c*F(1,16))*tt+(1+e)*lam)**2)
def c3b(e,w=F(3,20)):
    return divide_1mx(4*(d*d+w*d*t*t)*w*d*(2+t)**2-((2*w*d+d*d*F(1,7))*tt+(1+e)*lam)**2)
def c3c(e): return divide_1mx((F(2,3)-t*F(1,9))*(2+t)*d*d-(1+e)*lam)
from math import lcm,comb
e=F(1,1000)
def lc(vals):
    k=1
    for v in vals: k=lcm(k,v.denominator)
    return k
def mono(i,X): return '' if i==0 else X if i==1 else f'{X} ^ {i}'
def polystr(cs,X):
    """univariate integer coefficients"""
    o=''
    for i,v in enumerate(cs):
        if v==0: continue
        sg=' - ' if v<0 else ' + '
        b=str(abs(v)); m=mono(i,X)
        o+=(sg if o else ('-' if v<0 else ''))+(b if not m else f'{b} * {m}')
    return o or '0'
def wrap(s,ind='    ',w=126):
    out=[];line=ind
    import re
    toks=re.split(r'(?<= [+-]) ',s)
    for k,tk in enumerate(toks):
        if len(line)+len(tk)+1>w: out.append(line.rstrip()); line=ind
        line+=tk+' '
    out.append(line.rstrip()); return '\n'.join(out)
def fr(v): return str(v.numerator) if v.denominator==1 else f'{v.numerator} / {v.denominator}'
def fac(a,b,X):   # factors (X-a)*da>=0, (b-X)*db>=0 as integer linear forms
    L=(f'{X}' if a==0 else f'({a.denominator} * {X} - {a.numerator})' if a.denominator>1 else f'({X} - {a})')
    R=(f'(1 - {X})' if b==1 else f'({b} - {X})' if b.denominator==1 else f'({b.numerator} - {b.denominator} * {X})')
    return L,R,F(a.denominator),F(b.denominator)
def bernu(cs,a,b): return line([F(c) for c in cs],a,b)
def univ(name,cs,a,b,X='x',priv='theorem'):
    """0 <= polystr(cs) for a<=X<=b ; cs integers"""
    n=len(cs)-1; B=bernu(cs,a,b); assert all(v>=0 for v in B),name
    L,R,da,db=fac(a,b,X)
    # p = sum C(n,i) B_i ((X-a)/(b-a))^i ((b-X)/(b-a))^(n-i);   L=da(X-a), R=db(b-X)
    T=[comb(n,i)*B[i]/(b-a)**n/da**i/db**(n-i) for i in range(n+1)]; K=lc(T); T=[int(v*K) for v in T]
    terms=[]
    for i,v in enumerate(T):
        if v==0: continue
        f=[str(v)]
        if i: f.append(L if i==1 else f'{L} ^ {i}')
        if n-i: f.append(R if n-i==1 else f'{R} ^ {n-i}')
        terms.append(' * '.join(f))
    rhs=' + '.join(terms)
    return f'''{priv} {name} {{{X} : ℝ}} (h₀ : {fr(a)} ≤ {X}) (h₁ : {X} ≤ {fr(b)}) :
    0 ≤
{wrap(polystr(cs,X),'      ')} := by
  have h₂ : 0 ≤ {L} := by linarith
  have h₃ : 0 ≤ {R} := by linarith
  have h : {K} * ({polystr(cs,X) if len(polystr(cs,X))<80 else chr(10)+wrap(polystr(cs,X),'      ')}) =
{wrap(rhs,'      ')} := by ring
  refine nonneg_of_mul_nonneg_right (h ▸ ?_) (by norm_num : (0 : ℝ) < {K})
  positivity

'''
def biv(name,p,boxes,X='x',Y='y'):
    """p: P. emits theorem for each box and returns the statement polynomial (integer cleared)"""
    m=p.matrix(); K0=lc([v for r in m for v in r]); m=[[int(v*K0) for v in r] for r in m]
    nx,ny=len(m)-1,len(m[0])-1
    pol_y=' + '.join(f'({polystr([m[i][j] for i in range(nx+1)],X)})'+('' if j==0 else f' * {mono(j,Y)}') for j in range(ny+1))
    out=''
    for k,(a,b,c,d) in enumerate(boxes):
        # Bernstein in y with polynomial coefficients in x
        rows=[line([F(v) for v in r],c,d) for r in m]    # rows[i][j]: coefficient of x^i in b_j
        Lx,Rx,_,_=fac(a,b,X); L,R,da,db=fac(c,d,Y)
        Cj=[[comb(ny,j)*rows[i][j]/(d-c)**ny/da**j/db**(ny-j) for i in range(nx+1)] for j in range(ny+1)]
        K=lc([v for r in Cj for v in r])
        nm=name if len(boxes)==1 else f'{name}{k+1}'
        terms=[]; hs=''
        for j,r in enumerate(Cj):
            r=[int(v*K) for v in r]
            if not any(r): continue
            from math import gcd
            g=0
            for v in r: g=gcd(g,v)
            r2=[v//g for v in r]
            out+=univ(f'{nm}_{j}',r2,a,b,X)
            f=[str(g),f'({polystr(r2,X)})']
            if j: f.append(L if j==1 else f'{L} ^ {j}')
            if ny-j: f.append(R if ny-j==1 else f'{R} ^ {ny-j}')
            terms.append(' * '.join(f)); hs+=f'  have c{j} := {nm}_{j} h₀ h₁\n'
        rhs=' + '.join(terms)
        out+=f'''theorem {nm} {{{X} {Y} : ℝ}} (h₀ : {fr(a)} ≤ {X}) (h₁ : {X} ≤ {fr(b)}) (k₀ : {fr(c)} ≤ {Y}) (k₁ : {Y} ≤ {fr(d)}) :
    0 ≤
{wrap(pol_y,'      ')} := by
{hs}  have h₂ : 0 ≤ {L} := by linarith
  have h₃ : 0 ≤ {R} := by linarith
  have h : {K} * (
{wrap(pol_y,'      ')}) =
{wrap(rhs,'      ')} := by ring
  refine nonneg_of_mul_nonneg_right (h ▸ ?_) (by norm_num : (0 : ℝ) < {K})
  positivity

'''
    return out,K0,wrap(pol_y,'      ')
if __name__=='__main__':
    o=''
    info={}
    for nm,(p,k),bx in (('two_low',c2(*low,e),(0,2,0,F(5,7))),('two_high',c2(*high(F(1098,1000)),e),(2,9,0,F(5,7))),('three_mid',c3a(e),(0,1,0,1))):
        txt,K0,st=biv(nm,p,pv(p,bx)); o+=txt; info[nm]=(K0,k)
    for nm,(p,k) in (('three_neg',c3b(e)),('three_big',c3c(e))):
        cs=[r[0] for r in p.matrix()]; K0=lc(cs); o+=univ(nm,[int(v*K0) for v in cs],F(0),F(1)); info[nm]=(K0,k)
    o+=univ('one_log',[1248,-2528,-16,38544,6784,-1000],F(2),F(9))
    b=x;G=F(153,20)-F(3,20)*b+F(1,10)*b*b; q1=(1-e)*(2+F(7,10)*b)*G-F(256,25)*b; cs=[r[0] for r in q1.matrix()]
    K0=lc(cs); bs=pv(q1,(0,9,0,0))
    for i,z in enumerate(bs): o+=univ(f'one_end{i+1}',[int(v*K0) for v in cs],z[0],z[1])
    head='''module

public import Mathlib

@[expose] public section

/-!
# Polynomials that are not negative on a rectangle

Generated by `verallgemeinerung/schutzverlauf-mischungen-lean/gen.py`. Each polynomial is written with coefficients `≥ 0` in the products
`(x - a) ^ i * (b - x) ^ j` (Bernstein form), first in `y`, then in `x`.
-/

namespace SIRS.MixedProtection.Poly

'''
    open(os.path.join(HERE, '..', '..', 'lean', 'SIRS', 'MixedProtection', 'Poly.lean'), 'w').write(head+o+'end SIRS.MixedProtection.Poly\n')
