"""How much would susceptibility and infectiousness have to vary with age, on top of the measured
contacts, before the endemic steady state becomes unstable?  Local search (gives upper bounds for the
threshold, proves nothing): maximise the real part of the leading oscillating eigenvalue over step
profiles with values in [1, F] and over R0 in [1.1, 19].
usage: distance.py MATRIX DISEASE[@R0MIN][~DIR] F...   (DIR: two letters, u or d: susceptibility and
infectiousness may only go up or down with age)"""
import sys
from core import *
import contacts as ct
from scipy.optimize import minimize

EDGES = np.array([0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 40])
CLS = np.searchsorted(EDGES, np.arange(85), side="right") - 1
M = len(EDGES)
D = {"p7": ("SIRS", 15, 7), "p30": ("SIRS", 15, 30), "p130": ("SIRS", 15, 130),      # pertussis-like, no latency
     "p7e": ("SEIRS", 15, 7), "p30e": ("SEIRS", 15, 30), "p130e": ("SEIRS", 15, 130),  # with 8 days latency
     "r": ("SEIRS", 7, 230 / 365),                                                   # RSV, 2 days latency
     "x10": ("SIRS", 7, 10), "x5": ("SIRS", 7, 5), "x2": ("SIRS", 7, 2)}             # setting of the known examples


def matrix(name):
    if name == "polymod":
        return ct.polymod()
    if name == "physical":
        return ct.polymod(physical=True)
    if name == "random":                                  # everybody meets everybody alike
        p = ct.ages("United-Kingdom")
        return np.outer(np.ones(85), 365 * 13 * p / p.sum())
    return ct.mistry(name)


def model(name):
    kind, dur, imm = D[name]
    lat = 2 if name == "r" else 8
    return models(kind, 365 / dur, 1 / imm, e=365 / lat)


class Track:
    """Real part of one eigenvalue, followed from the previous evaluation."""

    mono = ""

    def __init__(self, m, C):
        self.m, self.C, self.lam, self.z = m, C, None, None

    def profile(self, x):
        """log susceptibility and log infectiousness on the age steps"""
        p = [x[:M], x[M:2 * M]]
        return [np.sort(v)[::1 if c == "u" else -1] if c else v for v, c in zip(p, self.mono or ("", ""))]

    def setup(self, x):
        sus, inf = (np.exp(v)[CLS] for v in self.profile(x))
        K = sus[:, None] * self.C * inf[None, :]
        K = K * ((1 + np.exp(x[-1])) / r0_factor(self.m, K))
        if self.lam is not None:
            lam, st, ok = _newton(self.m, K, self.lam, 1e-9)
        if self.lam is None or not ok:
            lam, st, ok = endemic(self.m, K, 1e-9)
        return K, lam, st, ok

    def newton(self, st, K, z, its=25):
        f0 = None
        for _ in range(its):
            G = st.G(np.array([z, z + 1e-5]))
            m0, m1 = (np.linalg.eigvals(K @ g) - 1 for g in G)
            a = m0[np.argmin(np.abs(m0))]
            b = m1[np.argmin(np.abs(m1 - a))]
            dz = -a * 1e-5 / (b - a)
            dz *= min(1, .5 / abs(dz))
            z = z + dz
            if abs(dz) < 1e-9:
                return z
            if z.real < -6 or z.imag < 1e-2:
                return None
        return None

    def value(self, x, fresh=False):
        K, lam, st, ok = self.setup(x)
        z = None
        if self.z is not None and not fresh:
            z = self.newton(st, K, self.z)
        if z is None:
            z = leading(st, K, ymax=20)
        if z is None or not ok:
            return -9.0, None, lam
        return z.real, z, lam

    def __call__(self, x):
        v, z, _ = self.value(x)
        return -v

    def grad(self, x):
        v, z, lam = self.value(x)
        self.z, self.lam = z, lam
        g = np.zeros(len(x))
        for i in range(len(x)):
            y = x.copy()
            y[i] += 1e-4
            g[i] = (self.value(y)[0] - v) / 1e-4
        return -v, -g


from core import _newton                                                      # noqa: E402


def search(m, C, F, rng, x0=None, rmin=1.1):
    best = (-9, None, None)
    L = np.log(F)
    bounds = [(0, L)] * (2 * M) + [(np.log(rmin - 1), np.log(18))]
    sus, inf = np.zeros(M), np.zeros(M)
    sus[:2], inf[2:4] = L, L
    begin = [np.r_[sus, inf, np.log(.4)],                                      # shape of the known examples
             np.r_[rng.uniform(0, L, 2 * M), rng.uniform(np.log(.2), np.log(5))]]
    if x0 is not None:                                                         # best profile for the smaller F, stretched
        begin.append(np.r_[x0[:-1] * L / max(x0[:-1].max(), 1e-9), x0[-1]])
    for x in begin:
        x[-1] = np.clip(x[-1], np.log(rmin - 1), np.log(18))
        t = Track(m, C)
        r = minimize(t.grad, x, jac=True, bounds=bounds, method="L-BFGS-B", options=dict(maxiter=25, maxfun=35))
        v, z, _ = Track(m, C).value(r.x)                                       # fresh evaluation
        if v > best[0]:
            best = (v, z, r.x)
    return best


if __name__ == "__main__":
    mat, dis = sys.argv[1:3]
    dis, _, Track.mono = dis.partition("~")
    dis, _, rmin = dis.partition("@")
    rmin = float(rmin or 1.1)
    C, m = matrix(mat), model(dis)
    rng = np.random.default_rng(1)
    x = None
    for F in map(float, sys.argv[3:]):
        v, z, x = search(m, C, F, rng, x, rmin)
        if z is None:
            print(mat, sys.argv[2], "F=%g" % F, "no oscillating eigenvalue found", flush=True)
            x = None
            continue
        n = "-"
        if v > 0:
            t = Track(m, C)
            K, lam, st, ok = t.setup(x)
            n = winding(st, K)
        print(mat, sys.argv[2], "F=%g" % F, "re=%.4f" % v, "im=%.3f" % z.imag, "R0=%.2f" % (1 + np.exp(x[-1])), "unstable", n,
              "sus", np.exp(Track(m, C).profile(x)[0]).round(1).tolist(), "inf", np.exp(Track(m, C).profile(x)[1]).round(1).tolist(), flush=True)
