"""Contact matrices with one-year age classes 0..84, in contacts per year.

polymod(...)  survey data, Mossong et al. 2008, Zenodo 10.5281/zenodo.3874557 (measured, noisy)
mistry(name)  Mistry et al. 2021, Zenodo 10.5281/zenodo.4287574 (inferred from census and survey data)
The data are downloaded by fetch_data.sh into $CONTACT_DATA and are not part of this repository.
"""
import glob
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
import pandas as pd

DATA = os.environ.get("CONTACT_DATA", "/tmp/contact_data")
MIX = glob.glob(DATA + "/*mixing-patterns*/data")[0] if glob.glob(DATA + "/*mixing-patterns*/data") else None
N = 85
ISO = {"DE": "Germany", "LU": "Luxembourg", "GB": "United-Kingdom", "FI": "Finland", "IT": "Italy", "NL": "Netherlands"}


def countries():
    return sorted(os.path.basename(f).split("_country_level")[0] for f in glob.glob(MIX + "/contact_matrices/*country_level_M_overall*"))


def ages(name):
    return np.loadtxt(f"{MIX}/age_distributions/{name}_country_level_age_distribution_85.csv", delimiter=",")[:, 1]


def mistry(name):
    return 365 * np.loadtxt(f"{MIX}/contact_matrices/{name}_country_level_M_overall_contact_matrix_85.csv", delimiter=",")


_cache = {}


def _polymod_raw():
    if not _cache:
        p = pd.read_csv(DATA + "/participant_common.csv").merge(pd.read_csv(DATA + "/hh_common.csv"))
        c = pd.read_csv(DATA + "/contact_common.csv", low_memory=False)
        p = p[p.part_age.notna()]
        lo = c.cnt_age_exact.fillna(c.cnt_age_est_min)
        hi = c.cnt_age_exact.fillna(c.cnt_age_est_max)
        # an age range is replaced by its midpoint; only one bound known: that bound
        c["age"] = ((lo.fillna(hi) + hi.fillna(lo)) / 2)
        _cache["p"], _cache["c"] = p, c[c.age.notna()]
    return _cache["p"], _cache["c"]


def polymod(country=None, physical=False, rng=None, width=1, adult=5):
    """Mean daily contacts by exact year of age, made reciprocal, times 365.
    rng: bootstrap over participants. Classes: `width` years below 20, `adult` years above;
    inside a class contacts are spread by population size."""
    p, c = _polymod_raw()
    if country:
        p = p[p.country == country]
        pop = ages(ISO[country])
    else:
        pop = np.mean([ages(x) / ages(x).sum() for x in ISO.values()], axis=0)
    pop = pop / pop.sum()
    if physical:
        c = c[c.phys_contact == 1]
    w = pd.Series(1.0, index=p.part_id)
    if rng is not None:
        w[:] = np.bincount(rng.integers(len(p), size=len(p)), minlength=len(p))
    edges = np.r_[np.arange(0, 20, width), np.arange(20, 71, adult), 200]
    pc = np.searchsorted(edges, p.part_age.values, side="right") - 1
    m = len(edges) - 1
    cc = c[c.part_id.isin(p.part_id)]
    pcls = pd.Series(pc, index=p.part_id)
    T = np.zeros((m, m))
    np.add.at(T, (pcls[cc.part_id].values, np.searchsorted(edges, cc.age.values, side="right") - 1), w[cc.part_id].values)
    den = np.bincount(pc, weights=w.values, minlength=m)
    T = T / np.maximum(den, 1)[:, None]
    cls = np.searchsorted(edges, np.arange(N), side="right") - 1
    P = np.bincount(cls, weights=pop, minlength=m)
    S = (P[:, None] * T + (P[:, None] * T).T) / 2
    rate = S / np.outer(P, P)                       # symmetric contact density
    rate = np.maximum(rate, 1e-6 * rate.max())
    return 365 * rate[np.ix_(cls, cls)] * pop[None, :]
