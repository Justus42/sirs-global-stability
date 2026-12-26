"""Contact matrices, own processing of the raw data. Contacts per year of one person of class j with class k."""
import csv, glob, os, numpy as np
D = os.environ.get("CONTACT_DATA", "/tmp/contact_data")
MX = glob.glob(D + "/*mixing-patterns*/data")[0]
ISO = dict(DE="Germany", LU="Luxembourg", GB="United-Kingdom", FI="Finland", IT="Italy", NL="Netherlands")
def names(): return sorted(os.path.basename(f)[:-len("_country_level_M_overall_contact_matrix_85.csv")] for f in glob.glob(MX + "/contact_matrices/*_country_level_M_overall_contact_matrix_85.csv"))
def pop(n):
    v = np.array([float(l.split(",")[1]) for l in open(f"{MX}/age_distributions/{n}_country_level_age_distribution_85.csv")]); return v / v.sum()
def mistry(n): return 365 * np.loadtxt(f"{MX}/contact_matrices/{n}_country_level_M_overall_contact_matrix_85.csv", delimiter=",")
def _num(s):
    try: return float(s)
    except ValueError: return None
_R = None
def raw():
    global _R
    if _R is None:
        hh = {r["hh_id"]: r["country"] for r in csv.DictReader(open(D + "/hh_common.csv"))}
        P = {r["part_id"]: (_num(r["part_age"]), hh[r["hh_id"]]) for r in csv.DictReader(open(D + "/participant_common.csv"))}
        Cn = []
        for r in csv.DictReader(open(D + "/contact_common.csv")):
            e, lo, hi = _num(r["cnt_age_exact"]), _num(r["cnt_age_est_min"]), _num(r["cnt_age_est_max"])
            if e is not None: lo = hi = e
            if lo is None and hi is None: continue
            lo, hi = (hi if lo is None else lo), (lo if hi is None else hi)
            Cn.append((r["part_id"], lo, hi, r["phys_contact"] == "1"))
        _R = P, Cn
    return _R
def polymod(country=None, physical=False, edges=None, rng=None, spread=False):
    """edges: lower ends of the classes. spread: age ranges spread evenly instead of set to the midpoint"""
    P, Cn = raw()
    e = np.r_[np.arange(20), np.arange(20, 71, 5)] if edges is None else np.asarray(edges)
    full = {"DE": "Germany", "LU": "Luxembourg", "GB": "United Kingdom", "FI": "Finland", "IT": "Italy", "NL": "Netherlands"}
    ids = [p for p, (a, c) in P.items() if a is not None and (country is None or c in (country, full[country]))]
    w = dict.fromkeys(ids, 1.0)
    if rng is not None:
        cnt = np.bincount(rng.integers(len(ids), size=len(ids)), minlength=len(ids)); w = dict(zip(ids, map(float, cnt)))
    m = len(e); T = np.zeros((m, m)); den = np.zeros(m)
    cl = lambda a: np.searchsorted(e, a, side="right") - 1
    for p in ids: den[cl(P[p][0])] += w[p]
    for p, lo, hi, ph in Cn:
        if p in w and w[p] and (ph or not physical):
            i = cl(P[p][0])
            if spread and hi > lo:
                y = np.arange(int(lo), int(hi) + 1); np.add.at(T[i], cl(y), w[p] / len(y))
            else: T[i, cl((lo + hi) / 2)] += w[p]
    T /= np.maximum(den, 1)[:, None]
    q = np.mean([pop(v) for v in ISO.values()], 0) if country is None else pop(ISO[country])
    c1 = cl(np.arange(85)); Q = np.bincount(c1, weights=q, minlength=m)
    S = Q[:, None] * T; S = (S + S.T) / 2 / np.outer(Q, Q); S = np.maximum(S, 1e-6 * S.max())
    return 365 * S[np.ix_(c1, c1)] * q[None], q, S[np.ix_(c1, c1)]
