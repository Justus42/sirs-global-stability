"""Examples C (2 cities) and D (3 cities), checked with exakt.py (Routh array on the full 4n x 4n matrix)."""
from fractions import Fraction as F
from exakt import report
f=lambda R:[[F(z) for z in r] for r in R]
def go(name,W,M,T,u,v):
    n=len(W);o=[F(1)]*n;d=[F(1,T)]*n;return report(name,f(W),f(M),o,o,d,d,u,v)
go('C',[['2.994','0.018'],['0.01','1.47']],[['0','5.4'],['0.002','1.4964']],1000,[F(1,6006),F(1,18018)],[F(1,2002),F(5,18018)])
k=1212
go('D',[[3,1,1],[0,2,4],[3,0,1]],[[2,6,0],[0,5,2],[1,0,0]],100,[F(4,k),F(6,k),F(6,k)],[F(6,k),F(4,k),F(2,k)])
