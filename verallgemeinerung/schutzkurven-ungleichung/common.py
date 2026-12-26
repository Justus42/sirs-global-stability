"""Shared pieces.  P is piecewise linear on a grid of step h: zeta falls into cell (kh,(k+1)h) with probability p_k and is uniform there.
Then E sin(w zeta) = |sinc-factor| * sum_k p_k sin(th (k+1/2)), th = wh mod 2pi, and Re Phat(iw) = E sin(w zeta)/w.  The signs of the two factors
flip together at every multiple of 2 pi, so Re Phat(iw) >= 0 for ALL w  <=>  sum_k p_k sin(th (k+1/2)) >= 0 for th in [0,pi]."""
import numpy as np


def lnm(a, b):                      # mean of ln over the segment a..b, with both derivatives
    d = b-a; sm = np.abs(d) < 1e-5*(a+b); d_ = np.where(sm, 1, d)
    v = np.where(sm, np.log((a+b)/2), (b*np.log(b)-a*np.log(a))/d_-1)
    return v, np.where(sm, .5/a, (v-np.log(a))/d_), np.where(sm, .5/b, (np.log(b)-v)/d_)


def fourier_rows(K, m=4):           # rows A with A p <= 0
    th = np.linspace(0, np.pi, m*K+1)[1:]; return -np.sin(np.outer(th, np.arange(K)+.5))
