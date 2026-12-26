"""Every numerical inequality used in SATZ.md, section 2 to 4.8, at R = 10^4, 10^5, ..., 10^12 (review of pull request 346).
For each one both sides are elementary in R; the margin is printed at R = 10^4 and must not shrink for larger R."""
from mpmath import mp, mpf, exp, log, sqrt, findroot, pi, cos, atan
mp.dps = 40
def checks(R):
    R = mpf(R); mu = exp(-R); d = exp(-R); th0 = 2 * mu + d
    c1 = findroot(lambda c: 3 * c**2 - 2 * c**3 - mpf('2.1') / R, sqrt(mpf('.7') / R)); th3 = 5 * exp(-mpf('.3') * R)
    b0 = log(1 / (2 * R * th3)); kp = 2 * log(8 * R); ka = 1 / c1; g = 160 / R; la = 2 * sqrt(g); a = mpf(1) / 32
    L = [("(4) s <= 1 + 1/R <= 2", 1 + 1 / R, 2),
         ("(5) 2mu+delta <= 3e^-R", th0, 3 * exp(-R) * (1 + mpf(10)**-30)),
         ("(6) theta0 + 2mu <= 5e^-R", th0 + 2 * mu, 5 * exp(-R) * (1 + mpf(10)**-30)),
         ("(8) mass left of z >= 0.3", mpf('.3'), (1 - 5 * exp(-R)) * exp(-mu) * (1 - exp(-mpf(3) / 8))),
         ("real part of first Fourier coeff > 0.9", mpf('.9'), (1 - 2 * mu) * cos(pi / 8) - 2 * mu),
         ("(9) (5/8+mu)/0.3 <= 2.1", (mpf(5) / 8 + mu) / mpf('.3'), mpf('2.1')),
         ("(9) c1^2 R >= 0.7", mpf('.7'), c1**2 * R), ("(9) c1^2 R <= 1.05", c1**2 * R, mpf('1.05')),
         ("(10) 2e^(-.3R)+3e^-R <= 5e^(-.3R)", 2 * exp(-mpf('.3') * R) + 3 * exp(-R), th3),
         ("4.5 contradiction (R.H.S. < L.H.S.)", mpf('1.4') * kp + mpf('.15') * log(16 * R / 3), mpf('.325') * b0),
         ("sup f~ <= 17", 16 + pi / (1 - exp(-2 * pi)) * d, 17),
         ("4.6 s >= 1/160", mpf(1) / 160, mpf(1) / 80 * exp(-(mu + mpf(5) / 8))),
         ("(12) lambda <= .26", la, mpf('.26')), ("(12) supersolution < .34", g * (la + 1 + 1 / la + 1 / la**2), mpf('.34')),
         ("kappa <= 1.2 sqrt R", ka, mpf('1.2') * sqrt(R)), ("(13) 6e c1^2 <= 17.2/R", 6 * exp(1) * c1**2 * R, mpf('17.2')),
         ("4.7 .43", mpf('17.2') / 40, mpf('.4301')),
         ("4.8(1) .53 sqrt R < .3 beta0", (mpf(19) / 16 - mpf(3) / 4) * ka, mpf('.3') * b0),
         ("4.8(3) .44 beta < 1.1 min", (mpf(3) / 4 + mpf(1) / 8 - a) / 2, mpf('.44')),
         ("4.8(3) distance z+2-3/4 >= 1.1", mpf('1.1'), 2 - mpf(1) / 8 - mpf(3) / 4),
         ("4.8 z+a in the pulse", mpf(1) / 20 + a, mpf(1) / 8)]
    return L
first = checks(10**4)
for i, (n, l, r) in enumerate(first):
    ok = all(checks(10**k)[i][1] <= checks(10**k)[i][2] for k in range(4, 13)); print("%-42s %12s <= %-12s %s" % (n, mp.nstr(l, 6), mp.nstr(r, 6), ok)); assert ok
