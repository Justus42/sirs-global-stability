"""Independent simulation from starts allowed by 4.1(iii) of arXiv 2210.04667v2 (only fully susceptible or currently infected).
Hint, no proof.  Upwind transport on a grid: A, C by time since infection; B, D by remaining infectious time and time since recovery.
Only mean infectivities enter, so with a start age independent of the strength U the run for D is also the run for U = 1."""
import numpy as np, sys
def run(ex, I0, xi, T=400., dt=.01):
    n = int(T / dt); t = np.arange(n + 1) * dt
    if ex in "AC":
        eps = 0.03 if ex == "C" else 0.; c = 4 / (2 + 3 * eps); m6 = int(round(6 / dt)); a = (np.arange(m6) + .5) * dt
        lam = c * ((a < 1) + eps / 2 * (1 - a / 6))
        top = 1. if ex == "A" else 6.
        m = np.where(a < top, xi(a / top), 0.); m = I0 * m / (m.sum() * dt)
        F = np.empty(n + 1)
        for i in range(n + 1):
            f = (lam * m).sum() * dt; s = max(1 - m.sum() * dt, 0); F[i] = f
            # Heun step for the inflow
            m2 = np.roll(m, 1); m2[0] = s * f
            f2 = (lam * m2).sum() * dt; s2 = 1 - m2.sum() * dt
            m2[0] = .5 * (s * f + s2 * f2); m = m2
        return t, F
    b = 8. if ex == "B" else 10.; mb = int(round(b / dt)); xg = (np.arange(mb) + .5) * dt
    Gam = (xg / b)**3 * (10 - 15 * xg / b + 6 * (xg / b)**2) if ex == "B" else np.zeros(mb)
    # residual infectious time: grid; eta law
    d0 = 10. if ex == "B" else 0.; kap = 1. if ex == "B" else 0.; c = 2 / (1 - np.exp(-10) / 2) if ex == "B" else 2.
    W = d0 + 25; mw = int(round(W / dt)); w = (np.arange(mw) + .5) * dt
    f = np.where(w > d0, np.exp(-(w - d0)), 0.); f /= f.sum() * dt
    # start: age xi = eta * (quantile function given by xi in (0,1)): residual w = eta(1-v), v with density xi
    rho_i = np.zeros(mw); psi = np.zeros(mw); v = (np.arange(200) + .5) / 200; pv = xi(v); pv = pv / pv.sum()
    for vi, pi in zip(v, pv):
        k = np.minimum((w * (1 - vi) / dt).astype(int), mw - 1); mass = I0 * pi * f
        np.add.at(rho_i, k, mass); np.add.at(psi, k, mass * c * np.exp(-kap * w * vi))
    rho_r = np.zeros(mb); F = np.empty(n + 1); dec = np.exp(-kap * dt)
    def SF(ri, ps, rr): return max(1 - (ri.sum() + rr.sum()) * dt + (Gam * rr).sum() * dt, 0), ps.sum() * dt
    for i in range(n + 1):
        s, fo = SF(rho_i, psi, rho_r); F[i] = fo; nn = s * fo
        rr = rho_r * np.exp(-Gam * fo * dt); out = rho_i[0]
        rr = np.concatenate([[out], rr[:-1]])
        ri = np.append(rho_i[1:], 0.) + dt * nn * f; ps = np.append(psi[1:], 0.) * dec + dt * nn * c * f
        rho_i, psi, rho_r = ri, ps, rr
    return t, F
if __name__ == "__main__":
    Fs = dict(A=1/6, C=1/6, D=1/11, B=.0669966194)
    starts = {"young": lambda v: np.exp(-8 * v), "uniform": lambda v: np.ones_like(v), "old": lambda v: np.exp(-8 * (1 - v))}
    for ex in "ACDB":
        for nm, xi in starts.items():
            for I0 in (.3, .7):
                t, F = run(ex, I0, xi, dt=.02)
                k = t > t[-1] - 60
                print("%s start %-8s I(0)=%.1f  F in the last 60 of 400 time units: %.4f .. %.4f   (F* = %.4f)" % (ex, nm, I0, F[k].min(), F[k].max(), Fs[ex]), flush=True)
