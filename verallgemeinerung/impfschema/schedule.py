"""One city with all-or-nothing protection and an arbitrary smooth spread of the booster interval.
Thin layer over ../auffrischung/model.py (same equilibrium, same characteristic function H, all non-infected
people are vaccinated, protected or not). Families of the interval V, all with mean M:
  gamma    Gamma with coefficient of variation cv
  sd       Gamma with standard deviation s days (cv = s / M)
  window   uniform on [M - W/2, M + W/2] (invitation spread evenly over a window of fixed width W days)
  wait     nobody before clock time tau = M - 1/nu, constant rate nu afterwards (shape = tau / M)
short_limit() returns the predicted growth rate for short infection, SATZ.md section 3."""
import os
import sys
import numpy as np
from scipy.optimize import brentq
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "auffrischung"))
from model import City as Base, YEAR, survival  # noqa: E402


class City(Base):
    def __init__(self, *a, family="gamma", shape=1.0, **k):
        super().__init__(*a, **k)
        self.family, self.shape = family, shape
        if family == "gamma":
            self.cv = shape

    def G(self, M):
        if self.family == "gamma" or not np.isfinite(M):
            return super().G(M)
        if self.family == "sd":
            return survival(self.mid, M, self.shape / M)
        if self.family == "window":
            W = min(self.shape, 2 * M)
            return np.clip((M + W / 2 - self.mid) / W, 0, 1)
        tau = self.shape * M
        nu = 1 / max(M - tau, 1e-12)
        return np.exp(-nu * np.clip(self.mid - tau, 0, None))

    def with_schedule(self, family, shape):
        c = object.__new__(City)
        c.__dict__.update(self.__dict__)
        c.family, c.shape = family, shape
        if family == "gamma":
            c.cv = shape
        return c

    def at_level(self, F):
        """equilibrium with force of infection F: solve for the mean interval M (None if there is none)"""
        E, Q = self.Q(F)

        def f(M):
            G = self.G(M)
            return F / self.beta + (G * E).sum() / (self.R0 * (G * Q).sum()) - 1
        lo, hi = .02 * self.T, self.n * self.h / 1.5
        if f(lo) * f(hi) > 0:
            return None
        M = brentq(f, lo, hi, xtol=1e-6)
        B = 1 / (self.R0 * (self.G(M) * Q).sum() * self.h)
        y = F / self.beta
        return dict(M=M, F=F, B=B, y=y, doses=B - self.gamma * y)

    def short_limit(self, eq):
        """(own frequency Omega, -(F + m + w0)/2, F + m + w0) with m = mean vaccination hazard of susceptibles"""
        F = eq["F"]
        G, (E, Q) = self.G(eq["M"]), self.Q(F)
        dG = -np.gradient(G, self.h)
        m = (Q * dG).sum() / (Q * G).sum()
        w0 = (self.Pe[0] - self.Pe[1]) / self.h
        d = F + m + w0
        return np.sqrt(F * self.gamma), -d / 2, d

    def near(self, eq, z):
        """Newton iteration from z"""
        H, _ = self.H_factory(eq)
        for _ in range(60):
            d = 1e-5 * abs(z)
            step = H(z) / ((H(z + d) - H(z - d)) / (2 * d))
            step *= min(1, .1 * abs(z) / abs(step))
            z -= step
            if abs(step) < 1e-11 * abs(z):
                return z
        return complex(np.nan)
