"""Rich families of candidate functions V for two cities, linear in the weights.

Every feature is a product of "atoms". An atom is a function of the state that vanishes at the
endemic equilibrium s*; we store its value and its time derivative along the flow, both computed
without cancellation near s*. Atoms, i = 1, 2:

    a_i  = (x_i - x_i*)/x_i*,   c_i = (z_i - z_i*)/z_i*,
    r    = p_1 y_1/h - p_1 y_1*/h*,  h = p.y, p = left Perron vector at s*   (infection share)
    e    = (h - h*)/h*
    k_i  = K_i - K_i*,   K_i = ln x_i + sum_j W_ij z_j/g_j     (conserved exactly when delta = 0)

and the "Goh" terms u - u* - u* ln(u/u*) for u = y_1, y_2, h, x_1, x_2, z_1, z_2 (their own gradient vanishes
at s*, so they may stand alone), and the entropy terms E_i = z_i ln(z_i/z_i*) - z_i + z_i*. A product needs at least two factors otherwise. So every feature
has gradient zero at s*, as any V with a minimum at s* must have.
"""
import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../numerik"))
from model import equilibrium  # noqa: E402

GOH = ("Gy1", "Gy2", "Gh", "Gx1", "Gx2", "Gz1", "Gz2", "Ez1", "Ez2")


def monomials(atoms, lo, hi):
    return [m for k in range(lo, hi + 1) for m in itertools.combinations_with_replacement(atoms, k)]


XZ = ("a1", "a2", "c1", "c2")
XZR = XZ + ("r",)
KK = ("k1", "k2")


def family(name):
    """List of features (tuples of atoms). Names are joined with '+'."""
    parts = {
        "classical": [("a1", "a1"), ("a2", "a2"), ("c1", "c1"), ("c2", "c2"), ("Gy1",), ("Gy2",)],
        "coupled": [("a1", "a1"), ("a2", "a2"), ("c1", "c1"), ("c2", "c2"), ("Gh",)],
        "logy": [("Gy1",), ("Gy2",)],
        "aa": [("a1", "a1"), ("a2", "a2")],
        "cc": [("c1", "c1"), ("c2", "c2")],
        "a12": [("a1", "a2")],
        "c12": [("c1", "c2")],
        "acii": [("a1", "c1"), ("a2", "c2")],
        "acij": [("a1", "c2"), ("a2", "c1")],
        "logs": [("Gy1",), ("Gy2",), ("Gh",)],
        "h": [("Gh",)],
        "logx": [("Gx1",), ("Gx2",)],
        "entz": [("Ez1",), ("Ez2",)],
        "logz": [("Gz1",), ("Gz2",)],
        "k2": monomials(KK, 2, 2),
        "k3": monomials(KK, 3, 3),
        "k4": monomials(KK, 4, 4),
        "kq": monomials(XZ + KK, 2, 2),
        "kr": [("r", "k1"), ("r", "k2")],
        "kc": monomials(XZ + KK, 3, 3),
        "q": monomials(XZ, 2, 2),
        "cub": monomials(XZ, 3, 3),
        "quart": monomials(XZ, 4, 4),
        "x3": monomials(("a1", "a2"), 3, 3),
        "x4": monomials(("a1", "a2"), 3, 4),
        "r2": [("r", m) for m in XZR],
        "r3": [("r",) + m for m in monomials(XZR, 2, 2)],
        "hr": [("e", "r", "r"), ("e", "r", "r", "r")],
        "hrx": [("e", "r", m) for m in XZR],
    }
    out = []
    for p in name.split("+"):
        out += [f for f in parts[p] if f not in out]
    return out


class System:
    def __init__(self, W, gamma, delta, features, reverse=False):
        self.W, self.g, self.d = (np.array(v, float) for v in (W, gamma, delta))
        self.x, self.y, self.z = equilibrium(self.W, self.g, self.d)
        self.n = 2
        self.I = self.W @ self.y
        x, y, W = self.x, self.y, self.W
        p = np.array([x[1] * W[1, 0] * y[0], x[0] * W[0, 1] * y[1]])
        self.p = p / (p @ y)
        self.th = self.p[0] * y[0]
        self.features = features
        self.sign = -1.0 if reverse else 1.0
        self.scale = np.ones(len(features))
        self.J = self._jacobian()
        self.quad = self._quad()
        self._set_scale()

    # --- atoms -------------------------------------------------------------------------------
    def atoms(self, y, z, x):
        """Values and time derivatives of all atoms; growth rates of y."""
        W, g, d, xs, ys, zs = self.W, self.g, self.d, self.x, self.y, self.z
        dy, dz = y - ys, z - zs
        dx = -dy - dz
        dx = np.where(x < .5 * xs, x - xs, dx)
        dG = dy @ W.T
        zdot = g * dy - d * dz
        xdot = -(dx * self.I + x * dG) + d * dz
        near = (dx * self.I + x * dG - g * dy) / y
        # y_j/y_i kept separate so that y -> 0 is exact
        far = x * (y @ W.T) / y - g
        grow = np.where(y > 0.5 * ys, near, far)
        ydot = grow * y
        h = y @ self.p
        rho = self.p[0] * y[:, 0] / h
        r = self.p[0] * self.p[1] * (dy[:, 0] * ys[1] - dy[:, 1] * ys[0]) / h
        e = dy @ self.p
        hdot = ydot @ self.p
        lx = np.where(abs(dx) < .1 * xs, np.log1p(np.maximum(dx / xs, -.5)), np.log(x / xs))
        lxdot = xdot / x
        M = W / g  # M_ij = W_ij/g_j
        k, kdot = lx + dz @ M.T, lxdot + zdot @ M.T
        val = {"a1": dx[:, 0] / xs[0], "a2": dx[:, 1] / xs[1], "c1": dz[:, 0] / zs[0],
               "c2": dz[:, 1] / zs[1], "r": r, "e": e, "k1": k[:, 0], "k2": k[:, 1]}
        dot = {"a1": xdot[:, 0] / xs[0], "a2": xdot[:, 1] / xs[1], "c1": zdot[:, 0] / zs[0],
               "c2": zdot[:, 1] / zs[1], "r": rho * (1 - rho) * (grow[:, 0] - grow[:, 1]), "e": hdot,
               "k1": kdot[:, 0], "k2": kdot[:, 1]}
        goh = {"Gy1": dy[:, 0] * grow[:, 0], "Gy2": dy[:, 1] * grow[:, 1], "Gh": e * hdot / h,
               "Gx1": dx[:, 0] * lxdot[:, 0], "Gx2": dx[:, 1] * lxdot[:, 1],
               "Gz1": dz[:, 0] * zdot[:, 0] / z[:, 0], "Gz2": dz[:, 1] * zdot[:, 1] / z[:, 1]}
        lz = np.where(abs(dz) < .1 * zs, np.log1p(np.maximum(dz / zs, -.5)), np.log(z / zs))
        goh["Ez1"], goh["Ez2"] = lz[:, 0] * zdot[:, 0], lz[:, 1] * zdot[:, 1]
        return val, dot, goh

    def raw(self, y, z, x):
        val, dot, goh = self.atoms(y, z, x)
        out = np.empty((len(y), len(self.features)))
        for k, f in enumerate(self.features):
            if f[0] in goh:
                out[:, k] = goh[f[0]]
                continue
            s = 0.0
            for i in range(len(f)):
                t = dot[f[i]]
                for j in range(len(f)):
                    if j != i:
                        t = t * val[f[j]]
                s = s + t
            out[:, k] = s
        return self.sign * out

    def phi(self, y, z, x):
        return self.raw(y, z, x) * self.scale

    def value(self, y, z, x):
        """Values of the features themselves (scaled)."""
        val, _, _ = self.atoms(y, z, x)
        G = lambda u, us: u - us - us * np.log(np.maximum(u, 1e-300) / us)
        goh = {"Gy1": G(y[:, 0], self.y[0]), "Gy2": G(y[:, 1], self.y[1]), "Gh": G(y @ self.p, 1.0),
               "Gx1": G(x[:, 0], self.x[0]), "Gx2": G(x[:, 1], self.x[1]),
               "Gz1": G(z[:, 0], self.z[0]), "Gz2": G(z[:, 1], self.z[1])}
        for i in range(2):
            goh[f"Ez{i+1}"] = z[:, i] * np.log(z[:, i] / self.z[i]) - z[:, i] + self.z[i]
        return np.stack([goh[f[0]] if f[0] in goh else np.prod([val[m] for m in f], axis=0)
                         for f in self.features], 1) * self.scale

    # --- second order at the equilibrium, coordinates d = (dy/y*, dz/z*) ----------------------
    def _jacobian(self):
        I2, O = np.eye(2), np.zeros((2, 2))
        S = np.concatenate([self.y, self.z])
        Dy, Dz = np.hstack([I2, O]), np.hstack([O, I2])
        Dx = -Dy - Dz
        inf = self.I[:, None] * Dx + self.x[:, None] * (self.W @ Dy)
        J = np.vstack([inf - self.g[:, None] * Dy, self.g[:, None] * Dy - self.d[:, None] * Dz])
        return J * S / S[:, None]

    def _quad(self):
        S = np.concatenate([self.y, self.z])
        E = np.eye(4) * S
        lin = {"a1": -(E[0] + E[2]) / self.x[0], "a2": -(E[1] + E[3]) / self.x[1],
               "c1": E[2] / self.z[0], "c2": E[3] / self.z[1],
               "r": self.p[0] * self.p[1] * (E[0] * self.y[1] - E[1] * self.y[0]),
               "e": self.p[0] * E[0] + self.p[1] * E[1]}
        for i in range(2):
            lin[f"k{i+1}"] = lin[f"a{i+1}"] + sum(self.W[i, j] / self.g[j] * E[2 + j] for j in range(2))
        hess = {"Gy1": np.outer(E[0], E[0]) / self.y[0], "Gy2": np.outer(E[1], E[1]) / self.y[1],
                "Gh": np.outer(lin["e"], lin["e"]),
                "Gx1": np.outer(lin["a1"], lin["a1"]) * self.x[0],
                "Gx2": np.outer(lin["a2"], lin["a2"]) * self.x[1],
                "Gz1": np.outer(E[2], E[2]) / self.z[0], "Gz2": np.outer(E[3], E[3]) / self.z[1]}
        hess["Ez1"], hess["Ez2"] = hess["Gz1"], hess["Gz2"]
        self.hess, Q = [], []
        for f in self.features:
            if f[0] in hess:
                H = hess[f[0]]
            elif len(f) == 2:
                H = np.outer(lin[f[0]], lin[f[1]])
                H = H + H.T
            else:
                H = np.zeros((4, 4))
            self.hess.append(H)
            M = H @ self.J
            Q.append((M + M.T) / 2)
        self.hess = np.array(self.hess)
        return self.sign * np.array(Q)

    def _set_scale(self):
        """Columns of comparable size on a fixed sample, relative to the classical terms."""
        from adversary import sample_states, decode
        q = sample_states(self, np.random.default_rng(0), 4000)
        s = decode(q)
        R = self.raw(*s)
        # reference: size of the terms with the explicit weights of ZIEL.md, point 2
        val, dot, goh = self.atoms(*s)
        ref = (abs(val["a1"] * dot["a1"]) * self.x[0] + abs(val["a2"] * dot["a2"]) * self.x[1]
               + abs(goh["Gh"]) + 1e-300)
        s = 1 / np.maximum(np.quantile(abs(R) / ref[:, None], 0.8, axis=0), 1e-12)
        self.scale = s
        self.quad = self.quad * s[:, None, None]
        self.hess = self.hess * s[:, None, None]
