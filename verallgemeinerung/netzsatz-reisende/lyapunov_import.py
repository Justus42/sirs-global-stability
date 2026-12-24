"""Force import h: V' <= 0 with the weights of SATZ.md, section 4, computed directly from the model.
Cities with one recovery rate (kappa = gamma = rho) and nu < rho, where the city function is explicit:
U = c*delta*N0/A * G(z) in the coordinates of impfung/SATZ.md, step 2. Control: weights c = 1/J*."""
import numpy as np
rng = np.random.default_rng(5)
G = lambda v, e: v - e - e*np.log(v/e)
def run(control, nets=1500, states=1000):
    bad = 0; worst = -9
    for _ in range(nets):
        n = rng.integers(1, 5); r = lambda s=1.2: np.exp(rng.normal(0, s, n))
        al, rho, de, mu = r(), r(), r(), r()*(rng.random(n) < .6); nu = rho*rng.uniform(0, .95, n)
        WA = np.exp(rng.normal(0, 1.2, (n, n)))*(rng.random((n, n)) < .5); WI = np.exp(rng.normal(0, 1.2, (n, n)))*(rng.random((n, n)) < .6)
        h = np.exp(rng.normal(-3, 2, n)); w = np.exp(rng.normal(0, 1.5, n)); WA = WA*w; WI = WI*w   # some cities infect much more
        A = mu+nu+de; X = (mu+de)/A
        WA = WA*X; WI = WI*X                                  # x, a, y divided by X (column j by X_j)
        ra, ry = al+rho+mu, rho+mu
        tau = 1/ra+al/(ra*ry); a = np.zeros(n)                # infected per unit of J
        for _ in range(100000):                               # equilibrium, monotone iteration from 0
            f = h+WA@a+WI@(al*a/ry); x = A/(A+f*(1+de*tau)); an = x*f/ra
            if (abs(an-a) <= 1e-15*an).all(): break
            a = an
        y = al*a/ry; f = h+WA@a+WI@y; J = ra*a; z = 1-x-a-y
        assert abs(J-x*f).max() < 1e-12*J.max() and abs(A*(1-x)-de*(a+y)-J).max() < 1e-12*max(A.max(), J.max()) and z.min() > 0
        M = x[:, None]*(WA*a+WI*y); P = M/J[:, None]; b = np.linalg.solve(np.eye(n)-P.T, np.ones(n)); c = b/J
        if control: c = 1/J
        q = c@(x[:, None]*WI*y); U = c*de*(a+y)/A
        # states around the equilibrium, deviations from 0.1 % to a factor of e^6 and more
        g = np.exp(rng.normal(0, 1, (states, 3, n))*10**rng.uniform(-3, .5, (states, 1, 1))*rng.choice([0, 1], (states, 3, n)))
        g[::2, 2] = g[::2, 1]; g[::4, 0] = 1                  # half of them: both stages deviate alike, a quarter: x = x*
        sx, sa, sy = x*g[:, 0], a*g[:, 1], y*g[:, 2]; sz = 1-sx-sa-sy; k = sz.min(1) > 0; sx, sa, sy, sz = sx[k], sa[k], sy[k], sz[k]
        F = sx*(h+sa@WA.T+sy@WI.T)
        dx = A*(1-sx)-de*(sa+sy)-F; da = F-ra*sa; dy = al*sa-ry*sy; dz = -(dx+da+dy)
        dV = (c*((1-x/sx)*dx+(1-a/sa)*da)+q/(al*a)*(1-y/sy)*dy+U*(1-z/sz)*dz).sum(1)
        scale = (c*(abs((1-x/sx)*dx)+abs((1-a/sa)*da))).sum(1)+1e-300; m = (dV/scale).max(); worst = max(worst, m); bad += m > 1e-9
    print('control' if control else 'proof weights', ': networks with V\' > 0:', bad, 'of', nets, ' largest V\'/scale %.2e' % worst)
run(False); run(True)
