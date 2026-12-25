"""Second method, written without core.py: direct time simulation of S-E-I-R by exact age.

Cohorts sit on age cells of width da = dt and move one cell per step, so ageing has no numerical
diffusion.  Within a step the force of infection is frozen at a midpoint estimate and
the three transitions are applied as a Strang splitting with exact exponentials (second order in dt).
No seasonality, no noise.

With nu set, immunity is lost in two steps R -> W -> S (each at rate 2/imm) and W is boosted back to R
at rate nu * force of infection; the second row of the state then holds W instead of E.

Two uses:
  growth()  starts close to the steady state and fits the growth rate and frequency of the swing;
  longrun() starts from an outbreak in an almost fully susceptible population and reports the swing
            left at the end - this also sees waves that coexist with a stable steady state.
"""
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np


class Sim:
    def __init__(self, K, dur, imm, lat=None, dt=1 / 100, h=1.0, nu=None):
        """K: lam_j = sum_k K_jk * (share infectious in class k), per year; dur, imm, lat in years;
        h: width of an age class in years"""
        self.K, self.dt, self.m, self.nu = K, dt, int(round(h / dt)), nu
        assert nu is None or lat is None
        self.n = len(K)
        self.N = self.n * self.m
        self.pg, self.pw = np.exp(-dt / 2 / dur), np.exp(-dt / 2 / imm * (1 if nu is None else 2))
        self.pe = None if lat is None else np.exp(-dt / 2 / lat)
        self.y = np.zeros((4, self.N))                     # share S, E, I, R of each age cell
        self.y[0] = 1

    def prev(self, y=None):
        y = self.y if y is None else y
        return y[2].reshape(self.n, self.m).mean(axis=1)

    def _half(self, y):                                    # loss of immunity, recovery, end of latency
        S, E, I, R = y
        if self.nu is not None:
            back = E * (1 - self.pw)
            down = R * (1 - self.pw)
            rec = I * (1 - self.pg)
            return np.array([S + back, E - back + down, I - rec, R - down + rec])
        back = R * (1 - self.pw)
        R, S = R - back, S + back
        if self.pe is not None:
            on = E * (1 - self.pe)
            E, I = E - on, I + on
        rec = I * (1 - self.pg)
        return np.array([S, E, I - rec, R + rec])

    def _half_rev(self, y):                                # same in reverse order (Strang)
        S, E, I, R = y
        rec = I * (1 - self.pg)
        I, R = I - rec, R + rec
        if self.nu is not None:
            down = R * (1 - self.pw)
            R, E = R - down, E + down
            back = E * (1 - self.pw)
            return np.array([S + back, E - back, I, R])
        if self.pe is not None:
            on = E * (1 - self.pe)
            E, I = E - on, I + on
        back = R * (1 - self.pw)
        return np.array([S + back, E, I, R - back])

    def _infect(self, y, l):
        z = y.copy()
        new = z[0] * -np.expm1(-np.repeat(l, self.m) * self.dt)
        z[0] = z[0] - new
        z[2 if self.pe is None else 1] += new
        if self.nu is not None:
            up = z[1] * -np.expm1(-self.nu * np.repeat(l, self.m) * self.dt)
            z[1] = z[1] - up
            z[3] = z[3] + up
        return z

    def force(self, y):
        """midpoint estimate of the force of infection, y = state after the first half step"""
        l = self.K @ self.prev(y)
        if self.pe is None:                                # without latency infections count at once
            l = (l + self.K @ self.prev(self._infect(y, l))) / 2
        return l

    def step(self, lam=None):
        y = self._half(self.y)
        z = self._half_rev(self._infect(y, self.force(y) if lam is None else lam))
        self.y[:, 1:] = z[:, :-1]                          # everybody gets older by dt = da
        self.y[:, 0] = (1, 0, 0, 0)

    def settle(self, lam):
        """fill all ages with the profile that belongs to a constant lam"""
        for _ in range(self.N + 1):
            self.step(lam)

    def run(self, years, w=None):
        out = []
        for _ in range(int(round(years / self.dt))):
            self.step()
            out.append(self.y[2].mean() if w is None else self.prev() @ w)
        return np.array(out)


def fit(x, dt, gap=0.1):
    """growth rate, frequency (per year) from x_{t+2} = a x_{t+1} + b x_t + c"""
    q = max(1, int(round(gap / dt)))
    x = x / x.mean()
    A = np.column_stack([x[q:-q], x[:-2 * q], np.ones(len(x) - 2 * q)])
    a, b, _ = np.linalg.lstsq(A, x[2 * q:], rcond=None)[0]
    r = np.roots([1, -a, -b])
    s = np.log(r[np.argmax(r.imag)].astype(complex)) / (q * dt)
    return s.real, abs(s.imag)


def growth(K, lam, dur, imm, lat=None, dt=1 / 200, h=1.0, nu=None, wait=20, years_fit=15, kick=1e-4):
    """The steady state of the time-stepping scheme differs from the exact one by O(dt^2).  The rows of
    K are rescaled by that tiny amount so that lam is its exact steady state; returned as `shift`."""
    s = Sim(K, dur, imm, lat, dt, h, nu)
    s.settle(lam)
    y = s._half(s.y)
    for _ in range(50):
        s.K = s.K * (lam / s.force(y))[:, None]
    shift = np.abs(s.K[:, 0] / K[:, 0] - 1).max()
    s.y[0], s.y[2] = s.y[0] - kick * s.y[2], s.y[2] * (1 + kick)
    s.run(wait)
    x = s.run(years_fit)
    return (*fit(x, dt), shift, np.ptp(x) / x.mean())


def longrun(K, dur, imm, lat=None, dt=1 / 100, h=1.0, nu=None, years=300, last=30, seed=1e-4):
    s = Sim(K, dur, imm, lat, dt, h, nu)
    s.y[0], s.y[2] = 1 - seed, seed
    x = s.run(years)
    q = int(round(last / dt))
    swing = [np.ptp(x[a:a + q]) / x[a:a + q].mean() for a in (len(x) // 2 - q, len(x) - q)]
    return swing, x
