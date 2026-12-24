"""Search for a counterexample to the theorem in SATZ.md, section 6: random networks (1 to 4 cities) that mix the NEW kinds of cities, R0 > 1, integrated
in the raw rates from two far apart starts; the equilibrium is computed separately. usage: netze.py seed networks"""
import sys, numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(int(sys.argv[1])); want = int(sys.argv[2]); done = 0; worst = 0; left = 0; kinds = dict(eta=0, F=0, gamma0=0)
def city():
    k = rng.choice(['eta', 'F', 'gamma0'])
    while True:
        mu, nu, ka, al, ga, de, da, dy, eta = np.exp(rng.normal(0, 1.2, 9)); mu *= .2
        if k == 'eta': da += eta; dy += eta
        if k == 'gamma0': ga = 0.; da += eta
        if k == 'F': eta = 0.; da *= rng.random() < .5
        rh, ro, eh = al+ka+da, ga+dy, de+eta; I1 = ka*(rh-ro) <= al*ga; I2 = ka*(eh-ro) <= al*ga
        if k == 'eta' and not (I1 or I2): continue
        if k == 'F':
            if I1 or I2: continue
            N = np.poly([-eh, -rh, -ro]); N[2] -= de*ka; N[3] -= de*(ka*ro+al*ga); L = np.sort(-np.roots(N).real)
            if (de+nu-L[1])*(rh-L[0])*(ro-L[0]) < (eh-L[1])*(L[1]-L[0])*(L[2]-L[0]): continue
        return k, (mu, nu, ka, al, ga, de, da, dy, eta)
while done < want:
    n = rng.integers(1, 5); cs = [city() for _ in range(n)]; mu, nu, ka, al, ga, de, da, dy, eta = np.array([c[1] for c in cs]).T; r = al+ka+mu+da; rho = ga+mu+dy; ez = de+mu+eta
    WA, WI = (np.exp(rng.normal(0, 1, (n, n)))*(rng.random((n, n)) < .6) for _ in 'ab'); WA[np.arange(n), (np.arange(n)+1) % n] += .3
    x0 = mu*ez/((mu+nu)*ez-de*nu); K = x0[:, None]*(WA/r+WI*al/(r*rho)); s = np.exp(rng.uniform(.1, 2.5))/abs(np.linalg.eigvals(K)).max(); WA *= s; WI *= s; F = np.ones(n)
    G0 = (ez-de*(ka*rho+al*ga)/(r*rho))/((mu+nu)*ez-de*nu); w = WA/r+WI*al/(r*rho)
    for _ in range(20000):
        Fn = w@(x0*F/(1+G0*F))
        if abs(Fn/F-1).max() < 1e-14: break
        F = Fn
    x = x0/(1+G0*F); a = x*F/r; y = al*a/rho; z = (nu*x+ka*a+ga*y)/ez; eq = np.concatenate([x, a, y, z])
    def f(t, u):
        x, a, y, z = u.reshape(4, n); J = x*(WA@a+WI@y); return np.concatenate([mu-(mu+nu)*x+de*z-J, J-r*a, al*a-rho*y, ka*a+ga*y+nu*x-ez*z])
    for st in (np.concatenate([x0, 1e-4*x0, 0*x0, 0*x0]), eq*np.exp(rng.normal(0, 2, 4*n))):
        s_ = solve_ivp(f, (0, 400/mu.min()), st, method='LSODA', rtol=1e-9, atol=1e-13); d = np.abs(s_.y[:, -1]/eq-1).max(); worst = max(worst, d); left += d > 1e-5
    done += 1
    for c in cs: kinds[c[0]] += 1
print('networks', done, 'cities', kinds, 'runs not at the equilibrium:', left, 'largest relative distance %.1e' % worst)
