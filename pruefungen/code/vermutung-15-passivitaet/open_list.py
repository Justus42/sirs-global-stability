"""STAND.md of vermutung-15-schwelle at commit d134df3: do the rows of the table and the three open items together cover all rates?

z3, exact.  Condition (N) contains a square root and is left as a free truth value, so the result holds whatever (N) says.
For the covering checks the inequality (c) and the limit on R0 are also free truth values, which proves more and is fast.
G = sqrt(R0) > 1.  Rows whose extra condition is not on (rates, R0) alone (small share q) are left out, which only makes it harder.
"""
from z3 import And, Bool, Not, Or, Real, Reals, Solver, sat, unsat

al, ka, ga, de, nu, mu, Gam, G = Reals('al ka ga de nu mu Gam G')
N, C_free, L_free = Bool('N'), Bool('C_free'), Bool('L_free')
r, g, b, A = al + ka + mu, ga + mu, nu + mu, nu + mu + de
S = al + ka + ga + 2 * mu
T_, G_ = r * g + de * g + de * al, g + al + ka - nu            # T = T_/(g A), G = G_/g
base = [al > 0, de > 0, g > 0, ka >= 0, ga >= 0, nu >= 0, mu >= 0, Gam * (al + g) == g * r, G > 1]
# R0 <= 1 + T/(T+G), written without division (T + G > 0 when G_ > 0)
limit_exists = nu < al + ka + ga + mu
def table(free):
    """all rows together, and the three open items; free: treat (c) and the limit on R0 as unknown truth values"""
    below_limit = And(limit_exists, L_free if free else (G * G - 1) * (T_ + A * G_) <= T_)
    ineq_c = C_free if free else (Gam - ka - mu) * (Gam + de) * (S + de + b - Gam) <= (b - Gam) * (S - Gam) * (S - Gam)
    pr56 = Or(ka == ga, And(nu <= ka, ka <= ga, nu < ga), And(nu < ga, ga < ka, de * (ka - nu) < (ga - nu) * (al + ka - nu)))
    long_immunity = And(6 * de <= Gam, b <= Gam, de + b <= 4 * g)
    a_ = And(ka < ga, N, (G - 1) * de <= 2 * b)
    b_ = And(ka < ga, N, b >= Gam, (G - 1) * de <= 2 * S)
    c_ = And(ka < ga, b >= Gam, ineq_c)
    rows = Or(pr56, below_limit, long_immunity, ka >= ga, a_, b_, c_)
    item1 = And(ka < nu, b < Gam, Not(below_limit), (G - 1) * de > 2 * b, Or(6 * de > Gam, de + b > 4 * g))
    item2 = And(b >= Gam, Not(below_limit), (G - 1) * de > 2 * b, (G - 1) * de > 2 * S, Not(ineq_c))
    return rows, item1, item2, Not(N)


rows, item1, item2, item3 = table(True)

def check(name, want, *facts):
    s = Solver()
    s.set('timeout', 40000)
    s.add(*base, *facts)
    got = s.check()
    print('ok   ' if got == want else f'WRONG ({got})', name)


check('rows and items 1-3 leave nothing out', unsat, Not(rows), Not(Or(item1, item2, item3)))
check('what no row covers has kappa < gamma and nu > kappa', unsat, Not(rows), Not(And(ka < ga, nu > ka)))
check('item 1: "delta + nu + mu > 4 g" adds nothing to "delta > Gamma/6"', unsat, ka < ga, b < Gam, de + b > 4 * g, 6 * de <= Gam)
check('item 1 always has the limit (nu < alpha + kappa + gamma + mu)', unsat, ka < ga, b < Gam, Not(limit_exists))
rows, item1, item2, item3 = table(False)
base += [al == 1, ka == 0, mu == 0]                            # examples are looked for among SEIRS rates without births
w = Real('w')                                                    # and with (N) as it stands, w = sqrt(Gamma (nu + mu))
base += [w >= 0, w * w == Gam * b,
         N == (b * ((S - Gam)**2 - (Gam - ka - mu) * (Gam + de)) + (ka + mu) * (S + de) * (Gam + de) >= (al + g) * (Gam - 2 * w) * (Gam + de))]
check('item 2 also occurs where there is no limit', sat, ka < ga, nu > ka, Not(rows), item2, Not(limit_exists))
for name, item, rest in (('1', item1, N), ('2', item2, N), ('3', item3, True)):
    check(f'item {name} is not empty, already for kappa = mu = 0', sat, Not(rows), item, rest)
check('control: without item 2 something is left out', sat, Not(rows), Not(Or(item1, item3)))
check('control: without item 1 something is left out', sat, Not(rows), Not(Or(item2, item3)))
