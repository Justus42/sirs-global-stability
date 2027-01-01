"""Independent recheck of Lemma 7 (ERWEITERUNG.md, PR 427).  Needs sympy.
Usage: python3 -I recheck.py [path of the author's extended_check.py]

Part 1  the algebra of (2), (3), (5), (7), case 3 and the two bounds for ln, symbolically.
Part 2  the polynomial inequalities, written down again from the text as rational functions; numerators by sympy.
        Positivity: x = (a+b X)/(1+X), y = (c+e Y)/(1+Y) maps X,Y >= 0 to the box; all coefficients >= 0 and nonzero extreme rows.
        In one variable also by counting real roots (Sturm).  Controls must fail.
Part 3  comparison with the author's polynomials: same up to a positive constant.
"""
import sys, importlib.util
import sympy as sp
R=sp.Rational
s,u,v,b,h,Y,i,q,c,w1,w2,g1,u1,u2,a,r,t,y,z,d,l=sp.symbols('s u v beta h Y i q c w1 w2 g1 u1 u2 a r t y z d l')
k2=R(3,20); kap=3/(3+b); dl=b/(3+b); k1=kap-k2
H=lambda x:k1*(x-1)+k2*(1-1/x)
zero=lambda e:sp.cancel(sp.together(e))==0
def ok(name,e): assert zero(e),name; print('  ok:',name)
print('Part 1')
# (2): two groups with weights w1, 1-w1 and 1/gamma = g1, w2
W=[(w1,g1,u1),(1-w1,w2,u2)]; av=lambda f:sum(w*f(g,x) for w,g,x in W)
ub=av(lambda g,x:x); G=av(lambda g,x:g*(x-1)); S=1+b*(1-v-G)
N=b*av(lambda g,x:H(x)*(v-x))+b*av(lambda g,x:g*(x-1)*(v-x))-b*G*(v-ub)
ok('(2)',(-ub*(1-1/S)-N)-(-ub*(S-1)/S+b*G*(1-ub)+b*av(lambda g,x:g*(x-1)**2)+b*av(lambda g,x:H(x)*(x-v))))
# (3), ln s written as l, h = beta-q-c
U=1-i; cc=b-q-h; ss=1+q
F3=U*q**2/ss-(q-l)+k2*cc*i**2/U+k1*b*i**2+dl*i*(h+q)+h**2/Y
ok('(3)',l-U*q/ss+h*i+h**2/Y+(b*U-cc)*H(U)-F3)
ok('(5) without the square',(F3-k2*cc*i**2/U-h**2/Y-dl*i*h)-((l-q/ss)-i*q*(3*q-b)/(ss*(3+b))+k1*b*i**2))
GG=R(153,20)-R(3,20)*b+b**2/10
ok('B0 at Y = 9-beta',k1*b-dl**2*(9-b)/4-b*GG/(3+b)**2)
ok("(6) derivative",sp.diff(sp.log(1+q)-q/(1+q)-q**2*(4+q)/(8*(1+q)**2),q)-q**2*(5-q)/(8*(1+q)**3))
M=q**2/ss-dl*b-(2*a-a**2)*(q-b)+9*a**2
ok('(7)',(U*q**2/ss-(q-l)+k1*b*i**2+dl*i*(q-(q-b))+i*((2*a-a**2)*(q-b)-9*a**2*U))-((l-q/ss)-M*i+(k1*b+9*a**2)*i**2))
ok('case 3 form of (3)',F3.subs(q,-d)-(U*d**2/(1-d)-(-l-d)+k2*(b+d-h)*i**2/U+k1*b*i**2-dl*i*(d-h)+h**2/Y))
ok('ln bound, case 3',sp.diff((z-1)*(z+5)/(4*z+2)-sp.log(z),z)-(z-1)**3/(z*(2*z+1)**2))
ok('ln bound, case 2',sp.diff(sp.log(1+q)-3*q*(2+q)/(6+6*q+q**2),q)-q**4/((1+q)*(6+6*q+q**2)**2))
assert sp.N(sp.log(3),30)>R(1098,1000) and sp.N(sp.log(10),30)>R(23,10)

print('Part 2')
X_,Y_=sp.symbols('X Y_')
def num(e,x1,x2,pos):
    """numerator of e over its denominator, which is checked to be positive at the sample point pos"""
    n,dn=sp.fraction(sp.together(e)); n,dn=sp.Poly(sp.expand(n),x1,x2),sp.expand(dn)
    return n if dn.subs(pos)>0 else -n
def positive(p,x1,x2,box):
    A,B,C,E=map(sp.nsimplify,box); n,m=p.degree(x1),p.degree(x2)
    e=sum(co*(A+B*X_)**j*(1+X_)**(n-j)*(C+E*Y_)**k*(1+Y_)**(m-k) for (j,k),co in p.terms())
    T=sp.Poly(sp.expand(e),X_,Y_); D=dict(T.terms())
    if min(D.values())<0: return False
    row=lambda f:any(f(j,k) for j,k in D)
    return row(lambda j,k:j==0) and row(lambda j,k:j==n) and row(lambda j,k:k==0) and row(lambda j,k:k==m)
def split(p,x1,x2,box,depth=7):
    if positive(p,x1,x2,box): return 1
    A,B,C,E=map(sp.nsimplify,box); at=lambda x0,y0:p.eval({x1:x0,x2:y0})
    if depth==0 or min(at(A,C),at(A,E),at(B,C),at(B,E),at((A+B)/2,(C+E)/2))<0: return 0
    tot=0
    for bx in ((A,(A+B)/2,C,(C+E)/2),((A+B)/2,B,C,(C+E)/2),(A,(A+B)/2,(C+E)/2,E),((A+B)/2,B,(C+E)/2,E)):
        k=split(p,x1,x2,bx,depth-1)
        if not k: return 0
        tot+=k
    return tot
def strip(p,f,x1,x2):
    k=0
    while True:
        Q,rem=sp.div(p,sp.Poly(f,x1,x2))
        if not rem.is_zero: return p,k
        p=Q; k+=1
def one(name,e,x1,lo,hi):
    """e > 0 on [lo,hi]: no real root there and positive at one end"""
    p=sp.Poly(sp.expand(e),x1); assert p.count_roots(lo,hi)==0 and p.eval(lo)>0,name; print('  proved (Sturm):',name); return p
def show(name,k,want=True): print('  %s: %s'%(name,'proved, %d boxes'%k if k else 'NOT proved')); assert bool(k)==want
P={}
one('G > 0',GG,b,0,9); one('beta < 2G',2*GG-b,b,0,9); one('10.24 beta < (2+0.7 beta)G',(2+R(7,10)*b)*GG-R(1024,100)*b,b,0,9)
aa=5*r/(12+6*r)
e=sp.factor(sp.together((kap-(1-aa)**2).subs(r,R(2,5)*b))); n_,d_=sp.fraction(e); assert d_.subs(b,1)>0
one('kappa >= (1-a)^2, divided by beta^2',sp.cancel(n_/b**2),b,0,9)
# case 2
def case2(lnlow,K=9,kk=k2):
    K1=kap-kk; MM=q**2/ss-dl*b-(2*aa-aa**2)*r+K*aa**2
    e=(4*(lnlow-q/ss)*(K1*b+K*aa**2)-MM**2).subs(r,q-b).subs(b,q*y)
    return strip(num(e,q,y,{q:R(1,3),y:R(1,7)}),q,q,y)[0]
zz=(q-2)/3; low=3*q*(2+q)/(6+6*q+q**2); high=R(1098,1000)+3*zz*(2+zz)/(6+6*zz+zz**2)
P['2a']=case2(low); P['2b']=case2(high)
show('case 2, q in [0,2]',split(P['2a'],q,y,(0,2,0,R(5,7)))); show('case 2, q in [2,9]',split(P['2b'],q,y,(2,9,0,R(5,7))))
print('    values at the corners of [0,2]x[0,5/7]:',[P['2a'].eval({q:x0,y:y0}) for x0 in (0,2) for y0 in (0,R(5,7))])
# case 3
D=1-t**2; Lb=(1-t)*(1+5*t)/(t*(2+t))-D
def case3a(K=9,kk=k2):
    hh=y*D; c1=D-hh; return 4*(D**2/t**2+kk*c1)*(kk*c1+hh**2/K)-(2*kk*c1+hh**2/K+c1**2/16+Lb)**2
def prep(e): return strip(num(e,t,y,{t:R(1,3),y:R(1,7)}),1-t,t,y)
P['3a'],k=prep(case3a()); show('case 3, 0<=h<=d (after division by (1-t)^%d)'%k,split(P['3a'],t,y,(0,1,0,1)))
P['3b'],k=prep(4*(D**2/t**2+k2*D)*k2*D-(2*k2*D+D**2/7+Lb)**2); one('case 3, h<0 (after division by (1-t)^%d)'%k,P['3b'].as_expr(),t,0,1)
P['3c'],k=prep(2/(3*t)-R(1,9)-Lb/D**2); one('case 3, h>d (after division by (1-t)^%d)'%k,P['3c'].as_expr(),t,0,1)
print('  controls')
show('case 2 with 12 instead of 9',split(case2(high,K=12),q,y,(2,9,0,R(5,7))),False)
show('case 2 with kappa_2 = 1/4',split(case2(high,kk=R(1,4)),q,y,(2,9,0,R(5,7))),False)
show('case 3 with kappa_2 = 1/10',split(prep(case3a(kk=R(1,10)))[0],t,y,(0,1,0,1)),False)

if len(sys.argv)>1:
    print('Part 3')
    sp_=importlib.util.spec_from_file_location('author',sys.argv[1]); A=importlib.util.module_from_spec(sp_); sp_.loader.exec_module(A)
    for key,ap,x1 in (('2a',A.case2(*A.low),q),('2b',A.case2(*A.high(A.F(1098,1000))),q),('3a',A.case3a()[0],t),('3b',A.case3b()[0],t),('3c',A.case3c()[0],t)):
        e=sp.Poly({k:R(c_.numerator,c_.denominator) for k,c_ in ap.c.items()},x1,y); ra=e.LC()/P[key].LC()
        assert ra>0 and (e-ra*P[key]).is_zero; print('  same polynomial up to the factor',ra,':',key)
