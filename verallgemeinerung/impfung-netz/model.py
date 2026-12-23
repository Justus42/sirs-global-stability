"""City model, kernel K and the certificate C, D of SATZ.md.  Rates already include births."""
import numpy as np


class City:
    def __init__(self, al, ka, g, nu, de):
        self.al, self.ka, self.g, self.nu, self.de = al, ka, g, nu, de
        self.r, self.m, self.A = al + ka, al + g, nu + de
        self.Gam = self.r * g / self.m
        self.D1, self.D0 = self.m + ka + de, self.m * (self.Gam + de)
        self.H = self.Gam * self.A / (self.Gam + de)
        w = np.sqrt(complex(self.D1**2 / 4 - self.D0))
        if abs(w) < 1e-7 * self.D1:
            w = 1e-7 * self.D1
        self.p = np.array([self.D1 / 2 - w, self.D1 / 2 + w])       # K(t) = Re sum c_i exp(-p_i t)
        k, c = nu - ka, self.m * (nu - self.Gam)
        self.c = np.array([(c - k * self.p[0]) / (self.p[1] - self.p[0]), (c - k * self.p[1]) / (self.p[0] - self.p[1])])

    def K(self, t):
        return (np.exp(-np.multiply.outer(t, self.p)) @ self.c).real

    def case(self):
        """which condition of the theorem applies"""
        if self.ka >= self.g:
            return "a" if self.de * (self.ka - self.nu) <= self.Gam * (self.nu + self.de) else None
        if self.nu >= self.ka and self.ka + self.de <= self.m:
            if 5 * self.de <= 6 * self.nu or (self.de <= 2 * self.nu and 50 * self.de <= self.m):
                return "b"
        return None

    def certificate(self):
        """rates p_i and masses c_i of C; D is then the positive part of -(de/H) K - C"""
        if self.ka >= self.g:
            k = max(self.ka - self.nu, 0.0)
            p = self.p.real
            w = np.array([self.m - p[0], p[1] - self.m]) / (p[1] - p[0])
            return p, self.de / self.H * k * w / p
        return np.array([self.D0 / self.D1]), np.array([self.rho() * self.de * (self.Gam - self.ka) / (self.Gam * self.A)])

    def rho(self):
        """mass of the smallest multiple of exp(-t D0/D1) above G, divided by the mass of G"""
        if self.p[0].imag == 0:
            x = self.p[0].real / self.p[1].real
            return (1 + x) ** 2 * np.exp(2 * x * x * np.log(x) / (1 - x * x))
        eta = np.arctan(abs(self.p[0].imag) / self.p[0].real)
        return 4 * np.cos(eta) ** 2 * np.exp(-2 * eta / np.tan(2 * eta))

    def grid(self, n=20001, span=45.0):
        t = np.linspace(0, 1, n)
        return span / min(self.p.real.min(), self.D1 / 2) * t**2

    def D(self, t):
        p, c = self.certificate()
        return np.maximum(-self.de / self.H * self.K(t) - np.exp(-np.multiply.outer(t, p)) @ (c * p), 0)

    def cost(self):
        t = self.grid()
        return self.certificate()[1].sum() + 2 * np.trapezoid(self.D(t), t)


def draw(rng, kind=None, width=3.0):
    while True:
        al, ka, g, nu, de = np.exp(rng.uniform(-width, width, 5))
        if rng.random() < 0.25:
            ka = 0.0
        c = City(al, ka, g, nu, de)
        if kind is None or c.case() == kind:
            return c
