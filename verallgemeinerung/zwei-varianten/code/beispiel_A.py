
"""Example A: 2 cities, W=[[4,1],[4,1]], M=[[1,4],[1,4]], recovery 1 per week, mean immunity (weeks):
variant 1: 200 / 150, variant 2: 150 / 200 (city 1 / city 2).  Example B: 3 cities, all rates identical."""
from fractions import Fraction as F
from exakt import report
o=[F(1),F(1)]
def A(T1,T2,k=4):
    R=k+1; a=F(R-1,R)/(2+T1+T2)
    return [[F(k),F(1)],[F(k),F(1)]],[[F(1),F(k)],[F(1),F(k)]],o,o,[F(1,T1),F(1,T2)],[F(1,T2),F(1,T1)],[a,a],[a,a]
if __name__=='__main__':
    print('u=v at equilibrium of A:',A(200,150)[6][0]); report('A 200/150',*A(200,150)); report('A control 160/150 (ratio below threshold)',*A(160,150)); report('A control 150/200 (reversed)',*A(150,200))
    # by hand: antisymmetric 4x4 block of A, coordinates z=4u1+u2, y=u1-u2, p1, p2
    from exakt import charpoly,routh
    lam=5*A(200,150)[6][0]; d1,d2=F(1,200),F(1,150)
    B=[[F(0),-3*lam,-3*lam,3*lam],[F(0),-2*lam-1,-2*lam,2*lam],[F(1,5),F(1,5),-d1,F(0)],[F(1,5),F(-4,5),F(0),-d2]]
    c=charpoly(B); print('4x4 block, characteristic polynomial',[str(z) for z in c],'roots right:',routh(c))
