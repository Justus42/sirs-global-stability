"""A city that section 3 leaves open but the wording of section 1 does not describe (exact integers and halves)."""
from fractions import Fraction as F
al,ka,ga,de,dA,dY,nu,eta=10,2,1,8,F(0),F(3,2),1,0
rhs=ka*(ga+dY)+al*ga
print('I1:',ka*(al+ka+dA),'<=',rhs,ka*(al+ka+dA)<=rhs,'| I2:',ka*de,'<=',rhs,ka*de<=rhs)
print('leaving stage 1 by recovery or death:',ka+dA,' leaving stage 2:',ga+dY,' -> stage 1 slower:',ka+dA<ga+dY,'| delta > gamma+dY:',de>ga+dY)
