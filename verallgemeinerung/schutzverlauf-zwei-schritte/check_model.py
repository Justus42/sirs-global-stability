"""1. Exact (sympy): the normal form of SATZ.md, section 2, and the equation for x, p, z.
2. Floating point: (U) in the original variables with the kappa(q) of the text, for random parameters.
3. Floating point: full model, 1 to 4 towns, random infectiousness curves; control: 20 fully protected stages in a row."""
import numpy as np, sympy as sp
from scipy.optimize import brentq
def symbolic():
    F, s, c, a, b, be = sp.symbols('F sigma c a b beta', positive=True)     # time unit: delta = 1
    xs = sp.symbols('xs', positive=True); ps = xs*F; rho = xs*(1+s*F); J = rho*F; zs = J/c
    assert sp.simplify(c*zs-(s*F*ps+ps)) == 0
    th, et, m, n = xs/rho, s*ps/rho, xs/zs, ps/zs
    w = sp.symbols('w'); x, p, z = a*xs, b*ps, w*zs
    L, Mm = c*z-rho*p/x, p/x+1/s-c*z/(s*p)
    X = th*a+et*b
    print('normal form of L + kappa M        :', sp.simplify((L+s*ps*be*Mm)/J-(w*(1-be/b)-(b/a)*(1-be*X/b))) == 0)
    print('theta+eta=1, n=m*eta/(theta*sigma):', sp.simplify(th+et-1) == 0, sp.simplify(n-m*et/(th*s)) == 0)
    print('S/rho = theta a + eta b           :', sp.simplify((x+s*p)/rho-X) == 0)
    X_, P_, Z_, FF, r = sp.symbols('x p z FF r', positive=True)
    dx, dp = -FF*X_+P_, -s*FF*P_+c*Z_-P_
    H1 = dx+dp-r*dx/X_; q1 = dx/X_-dp/(s*P_)
    print("(x+p-rho ln x)', q'               :", sp.simplify(H1-(-FF*(X_+s*P_-r)+c*Z_-r*P_/X_)) == 0,
          sp.simplify(q1-(P_/X_+1/s-c*Z_/(s*P_))) == 0)
def U(runs=400, curves=12, seed=1):
    rng = np.random.default_rng(seed); worst = np.inf; bad = 0; bound = True
    for _ in range(runs):
        s = rng.choice([rng.uniform(.005, .995), 10**rng.uniform(-2.5, 0)]); c = 10**rng.uniform(-3, 3)
        rho = rng.choice([rng.uniform(.01, .99), 10**rng.uniform(-3, 0), 1-10**rng.uniform(-3, 0)])
        F = brentq(lambda f: rho*(1+f)/(1+s*f)+rho*f/c-1, 1e-12, 1e9); xs = rho/(1+s*F); ps = xs*F; C = rho*F
        for q in np.log(xs)-np.log(ps)/s+rng.normal(0, 1, curves)*10**rng.uniform(-2, 1, curves):
            # curve: x = exp(q + lnp/s); start where x+p=1
            g = lambda v: np.exp(min(q+v/s, 50))+np.exp(v)-1
            v0 = brentq(g, -abs(q)*s-50*s-50, 0) if g(0) > 0 else 0.
            v = v0-np.concatenate([[0], np.logspace(-9, np.log10(60), 4000)]); p = np.exp(v); x = np.exp(q+v/s)
            ok = (x > 1e-250); p, x, v = p[ok], x[ok], v[ok]; z = np.maximum(-np.expm1(np.log(x+p)), 0); z[0] = 0
            A = c*z-rho*p/x-C*np.log((x+s*p)/rho); B = p/x+1/s-c*z/(s*p)
            k = -A/B; lo = k[B < 0].max(initial=-np.inf); up = k[B > 0].min(initial=np.inf)
            kap = max(lo, min(up, s*ps)); bound &= (0 <= kap <= rho*(1+1e-9))
            e = (A+kap*B)/(np.abs(A)+np.abs(kap*B)+1e-300); bad += e.max() > 1e-9; worst = min(worst, -e.max())
    print(f'(U) with kappa = max(l, min(u, sigma p*)): {runs*curves} curves, violated {bad}, smallest relative slack {worst:.1e}, 0<=kappa<=rho: {bound}')
def simulate(runs, control, seed=3, T=1000., dt=.1):
    rng = np.random.default_rng(seed); out = []
    for _ in range(runs):
        N = 1 if control else rng.integers(1, 5); K = int(20/dt); u = (np.arange(K)+.5)*dt
        c = 10**rng.uniform(-.7, .3, N); d = 10**rng.uniform(-1.5, .5, N); s = rng.uniform(0, 1, N)
        h = np.zeros((N, N, K))
        for i in range(N):
            for j in range(N):
                if i == j or rng.random() < .6 or (i+1) % N == j:
                    w = rng.uniform(.1, 2); h[i, j] = np.exp(-c[j]*u)*(rng.uniform(0, .05)+np.exp(-((u-rng.uniform(0, 4))/w)**2))*(1 if i == j else .1)
        if control: h[0, 0] = np.exp(-u); s[:] = 0
        R0 = rng.uniform(2, 5) if control else 10**rng.uniform(.05, 1)
        h *= R0/max(abs(np.linalg.eigvals(h.sum(2)*dt)))
        steps = int(T/dt); J = np.zeros((steps+K, N)); J[:K] = rng.uniform(0, .05, N)*(rng.random((K, 1)) < .5)
        z = rng.uniform(.0, .5, N); p = (1-z)*rng.random(N); zz = np.zeros(20); rec = np.zeros((steps, N)); hr = h[:, :, ::-1]
        for t in range(steps):
            F = np.einsum('ijk,kj->i', hr, J[t:t+K])*dt; x = 1-zz.sum() if control else 1-z-p; p = 0*p if control else p; S = x+s*p; j = S*(1-np.exp(-F*dt))/dt
            nx, np_ = x*(1-np.exp(-F*dt)), p*(1-np.exp(-s*F*dt)); J[t+K] = (nx+np_)/dt
            if control: zz = zz*(1-1.*dt)+np.r_[nx, zz[:-1]*1.*dt]
            else: z, p = z+nx+np_-c*z*dt, p-np_+c*z*dt-d*p*dt
            rec[t] = J[t+K]
        tail = rec[-int(300/dt):]; out.append((tail.max(0)/np.maximum(tail.min(0), 1e-300)-1).max())
    out = np.array(out); print('control (20 full stages, mean 20)' if control else 'two steps', runs, 'runs, still waving by >1% at the end:', (out > .01).sum(), ' largest', f'{out.max():.1e}')
if __name__ == '__main__':
    import sys
    {'sym': symbolic, 'U': U, 'sim': lambda: simulate(60, False), 'control': lambda: simulate(8, True)}[sys.argv[1]]()
