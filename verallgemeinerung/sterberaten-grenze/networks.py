"""Rates of the three example networks. Every number is exact (as a decimal). Ring of n units; a unit is a chain of cities, each city
is infected only by its predecessor. City: births muS (S-size 1 without infection if nu=0),
  x' = birth - (muS+nu) x - F x + del z ,  y' = F x - (gam+muI) y ,  z' = gam y + nu x - (del+muR) z ,  F = W * y(predecessor).
Fstar is the pressure at the equilibrium; it fixes W = Fstar / ystar(predecessor), a rational number.
A and C belong to the main theorem with arbitrary death rates (all del > 0), B to the network theorem with deaths."""
def M(muS, mu, gam, dl, Fstar, nu=0.0, muR=None):
    return dict(birth=muS, muS=muS, muI=mu, muR=mu if muR is None else muR, nu=nu, gam=gam, dl=dl, F=Fstar)
def C(mu, gam, Fstar, dl=0.0):   # one death rate, lifelong (dl = 0) or very long immunity, no vaccination
    return dict(birth=mu, muS=mu, muI=mu, muR=mu, nu=0.0, gam=gam, dl=dl, F=Fstar)
NETS = {
    # A: susceptible people die 12,000 times as fast as the infected and the immune in M, 800 cities
    'A': dict(n=400, unit=[M(2400., 0.2, 2e5, 2e5, 8.2e6), C(0.001, 2e5, 0.85, 1e-6)]),
    # B: model of the network theorem with deaths: only the immune have additional deaths (2640), and the susceptible are vaccinated
    'B': dict(n=400, unit=[M(0.02, 0.02, 2e5, 3e9, 1.8e8, nu=3e10, muR=2640.02), C(0.001, 2e5, 0.85)]),
    # C: factor 6,000, 1,500 cities
    'C': dict(n=500, unit=[M(1740., 0.29, 2e5, 2e5, 6.5e6), C(0.001, 2e5, 0.49, 1e-6), C(0.001, 2e5, 0.48, 1e-6)]),
}
def equilibrium(c):
    r = c['gam'] + c['muI']; e = c['dl'] + c['muR']
    # y = F x / r, z = (gam F/r + nu) x / e
    zx = (c['gam']*c['F']/r + c['nu'])/e
    x = c['birth']/(c['muS'] + c['nu'] + c['F'] - c['dl']*zx)
    return x, c['F']*x/r, zx*x
