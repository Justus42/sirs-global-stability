"""Is the case table in SATZ.md, section 1 complete and disjoint, and does every row meet the hypotheses of the theorem
it cites?  Exact arithmetic in the original rates (births included), with zeros and ties drawn on purpose.
Also the subcases inside sections 4 and 5.  sqrt is avoided: comparisons are squared, or nu is a square."""
import random
from collections import Counter
from fractions import Fraction as F
rnd = random.Random(2); C = Counter()


def r(zero=.25):
    return F(0) if rnd.random() < zero else F(rnd.choice([1, 1, 1, 2, 3, 5, 7, 30, 1000]), rnd.choice([1, 1, 2, 3, 10, 1000]))


while C['rates'] < 400000:
    al, ka, ga, de, nu, mu = r(0), r(), r(), r(), r(), r(.5)
    if ga + mu == 0: continue
    if rnd.random() < .15: ga = ka or ga
    if ga + mu == 0: continue
    G = (ga + mu) * (al + ka + mu) / (al + ga + mu)
    if rnd.random() < .2 and G >= mu: nu = G - mu
    if rnd.random() < .1: nu = ka
    if de + mu == 0: continue                       # R0 = 0 or undefined
    C['rates'] += 1
    rows = [de == 0, de > 0 and ka >= ga, de > 0 and ka < ga and nu <= ka,
            de > 0 and ka < ga and nu > ka and nu + mu >= G, de > 0 and ka < ga and nu > ka and nu + mu < G]
    assert sum(rows) == 1; i = rows.index(True); C['row %d' % (i + 1)] += 1
    if i == 0: assert mu > 0
    if i == 1:
        satz1 = nu + mu >= G or (ga - nu) * (al + ka - nu) <= de * (ka - nu)
        partA = ka == ga                             # one recovery rate, rho + mu > 0
        partB = nu < ga < ka and de * (ka - nu) < (ga - nu) * (al + ka - nu)
        assert satz1 or partA or partB; C['row 2: ' + ('Satz 1' if satz1 else 'A' if partA else 'B')] += 1
    if i == 2: assert nu <= ka <= ga and nu < ga      # part B, type I, needs alpha, gamma - nu > 0
    if i >= 3:
        # units Gamma = 1, births absorbed
        k, g, n, d, a = (ka + mu) / G, (ga + mu) / G, (nu + mu) / G, de / G, al / G
        m, S, B, q = a + g, a + k + g, 1 - k, a + k
        assert 0 < B <= 1 and q * g == m and g > 1 and q > 1 and a > B and m >= 4 * B and (m - k) ** 2 >= 4 * m * B
        f = S - 1
        assert f == m - B and f >= 3 * B and 3 * m <= 4 * f and S >= 2
        if i == 3: C['4.1' if n <= 4 * S else '4.2'] += 1
        else: assert k < n < 1; C['5'] += 1
print(dict(C))
