"""Direct attack: if both beta and beta2 are annual, the states of two consecutive years and h obey a closed ODE.
Start it from random states and see how long it lives with beta > 0, h > 0, S2 > 0, R2 >= 0 and whether DP ever changes sign."""
import sys
import numpy as np
from scipy.integrate import solve_ivp


def one(rng):
    while True:
        g = 365/rng.uniform(4, 30); d = 10**rng.uniform(-1.7, .7); D = d*10**rng.uniform(-1.3, 1.3)
        s = rng.uniform(.03, .97, 2); i = 10**rng.uniform(-5, -1, 2); b = g*10**rng.uniform(-.3, 1.3)
        if (s+i > 1).any(): continue
        DP = (1-i[1])/s[1]-(1-i[0])/s[0]; DI = i[1]-i[0]
        h = 1+(D-d)*DP/(d*DP-b*DI)
        if h > 0 and (h*s+i < 1).all(): break
    def beta(u):
        i0, i1 = np.exp(u[1]), np.exp(u[3])
        return (d*u[4]-D)*((1-i1)/u[2]-(1-i0)/u[0])/((u[4]-1)*(i1-i0))
    def f(t, u):
        i0, i1 = np.exp(u[1]), np.exp(u[3]); b = beta(u)
        return [-b*u[0]*i0+d*(1-u[0]-i0), b*u[0]-g, -b*u[2]*i1+d*(1-u[2]-i1), b*u[2]-g,
                (u[4]-1)*b*i0-(D-d)*u[4]-(d*u[4]-D)*(1-i0)/u[0]]
    ok = lambda t, u: min(beta(u)/g-.01, 200-beta(u)/g, u[4], 1-u[4]*u[0]-np.exp(u[1]), 1-u[4]*u[2]-np.exp(u[3]))
    ok.terminal = True
    with np.errstate(all="ignore"):
        r = solve_ivp(f, (0, 1), [s[0], np.log(i[0]), s[1], np.log(i[1]), h], method="LSODA", rtol=1e-9, atol=1e-11, events=ok)
    y = r.y; i0, i1 = np.exp(y[1]), np.exp(y[3])
    P = (1-i1)/y[2]-(1-i0)/y[0]
    return r.t[-1], P.min()*P.max() > 0, np.abs(P/P[0]).min(), (D/d)


if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1])); n = int(sys.argv[2])
    v = np.array([one(rng) for _ in range(n)], float)
    print(f"{n} starts: DP kept its sign in {int(v[:,1].sum())}; survival time median {np.median(v[:,0]):.3f} y, 99% {np.quantile(v[:,0],.99):.2f} y, max {v[:,0].max():.2f} y; reached a full year: {(v[:,0]>=1).sum()}; smallest |DP/DP(0)| {v[:,2].min():.1e}")
