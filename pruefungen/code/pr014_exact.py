"""Exact attack on step 1 of the proof in pull request 14: "every term that is the largest one falls".

Written for the review, independent of the Lean code and of check_faces.py. Only rational numbers.

One city, r = g/d, X, Y the equilibrium, F = g Y / X the force of infection there, w = sum_j W_ij > F.
Deviations p, q, force f. With a = V > 0 the state satisfies
  |p| <= a, |q| <= b a, |p - q| <= m a, p >= -1, q >= -1, x = X - Y (p + r q) >= 0,
  max(0, (1 - a) F) <= f <= min(w, (1 + a) F)                (all that the other cities can do)
  p' = (x f - g Y (1 + p)) / Y,   q' = d (p - q).
On each face (one term equal to a) one coordinate is left. The derivative is affine in it for fixed f
and affine in f, so its maximum over the face is attained at one of at most four corners. Checking the
corners therefore decides the claim EXACTLY for the given (g, d, w, Y, b, m, a), for any network.
"""
import random
from fractions import Fraction as Q


def corners(g, d, w, Y, b, m, a, faces):
    """(face, derivative of the largest term) at all corners of the faces."""
    r = g / d
    X = 1 - (1 + r) * Y
    F = g * Y / X
    flo, fhi = max(Q(0), (1 - a) * F), min(w, (1 + a) * F)
    for face in faces:
        # p = p0 + t, q = q0 + t * k
        p0, kp, q0, kq = {"+p": (a, 0, Q(0), 1), "-p": (-a, 0, Q(0), 1),
                          "+q": (Q(0), 1, b * a, 0), "-q": (Q(0), 1, -b * a, 0),
                          "+pq": (m * a, 1, Q(0), 1), "-pq": (-m * a, 1, Q(0), 1)}[face]
        lo, hi, empty = None, None, False
        # constraints c0 + c1 t >= 0
        for c0, c1 in [(a - p0, -kp), (a + p0, kp), (b * a - q0, -kq), (b * a + q0, kq),
                       (m * a - (p0 - q0), -(kp - kq)), (m * a + (p0 - q0), kp - kq),
                       (1 + p0, kp), (1 + q0, kq), (X - Y * (p0 + r * q0), -Y * (kp + r * kq))]:
            if c1 == 0:
                empty |= c0 < 0
            elif c1 > 0:
                lo = -c0 / c1 if lo is None else max(lo, -c0 / c1)
            else:
                hi = -c0 / c1 if hi is None else min(hi, -c0 / c1)
        if empty or lo > hi or flo > fhi:
            continue
        for t in {lo, hi}:
            p, q = p0 + kp * t, q0 + kq * t
            for f in {flo, fhi}:
                dp = ((X - Y * (p + r * q)) * f - g * Y * (1 + p)) / Y
                dq = d * (p - q)
                yield face, {"+p": dp, "-p": -dp, "+q": dq, "-q": -dq,
                             "+pq": dp - dq, "-pq": dq - dp}[face]


def S(g, d, w):
    return (g**2 - d**2) * (w + d) < 2 * g * d**2


def shape(g, d, w, b, m):
    return b > 1 and m > 0 and g * (m - 1) < d and \
        g * (b + 1 - m) + w * max((1 + g / d) * b - m, 0) < d * m


def rnd(rng, lo, hi, den=997):
    return lo + (hi - lo) * Q(rng.randint(1, den - 1), den)


def find_shape(g, d, w, tries=400):
    e = min(Q(1), d / g) / 2
    for _ in range(tries):
        if shape(g, d, w, 1 + e, 1 + d / g - e):
            return 1 + e, 1 + d / g - e
        e /= 2
    return None


def city(rng, mode):
    g = rnd(rng, Q(0), Q(1)) * Q(10) ** rng.randint(-1, 1)
    w = g * (1 + rnd(rng, Q(0), Q(1)) * Q(10) ** rng.randint(-2, 3))
    if mode == "d=g":
        d = g
    elif mode == "d>g":
        d = g * (1 + rnd(rng, Q(0), Q(1)) * Q(10) ** rng.randint(-4, 3))
    else:  # d < g, as close as possible to the limit of S from above ("S") or below ("not S")
        lo, hi = Q(0), g
        for _ in range(40):
            mid = Q((lo + hi) / 2).limit_denominator(10**12)
            lo, hi = (lo, mid) if S(g, mid, w) else (mid, hi)
        d = hi if mode == "S" else lo * rnd(rng, Q(1, 2), Q(99, 100))
    # any equilibrium with 0 < F < w, i.e. g Y < w (1 - (1 + g/d) Y)
    top = w / (g + w * (1 + g / d))
    Y = top * (rnd(rng, Q(0), Q(1)) if rng.random() < .7 else 1 - Q(1, 10 ** rng.randint(3, 9)))
    if rng.random() < .15:
        Y = top / 10 ** rng.randint(3, 9)
    return g, d, w, Y


def level(rng, below_one=False):
    k = rng.randint(0, 3)
    if k == 0:
        return Q(1, 10 ** rng.randint(1, 12))            # near the equilibrium
    if k == 1:
        return 1 - Q(1, 10 ** rng.randint(1, 12))        # some y_i almost zero
    if k == 2 or below_one:
        return rnd(rng, Q(0), Q(1))
    return 1 + rnd(rng, Q(0), Q(1)) * Q(10) ** rng.randint(-6, 3)  # only without the term -p


ALL = ["+p", "-p", "+q", "-q", "+pq", "-pq"]


def run(seed, cities, mode, control=None):
    rng = random.Random(seed)
    n = bad = noshape = 0
    assert all(type(v) is Q for v in city(rng, mode)), "rounding would make the check worthless"
    worst = {}
    for _ in range(cities):
        g, d, w, Y = city(rng, mode)
        if control == "S violated":
            b, m = 1 + Q(1, 10**6), 1 + d / g - Q(1, 10**6)
            noshape += find_shape(g, d, w, 60) is None
        elif control == "m too large":
            b, m = 1 + Q(1, 10**6), (1 + d / g) * Q(11, 10)
        else:
            found = find_shape(g, d, w)
            if found is None:
                noshape += 1
                continue
            b, m = found
            if rng.random() < .5:  # another admissible pair, not the one of the proof
                b2, m2 = 1 + rnd(rng, Q(0), Q(2)), m * rnd(rng, Q(1, 3), Q(1))
                if shape(g, d, w, b2, m2):
                    b, m = b2, m2
        for _ in range(4):
            a = level(rng, below_one=control in ("S violated", "m too large"))
            faces = ALL if a < 1 else [f for f in ALL if f != "-p"]
            if control == "V >= 1 with -p":
                a, faces = Q(1), ["-p"]
            for face, v in corners(g, d, w, Y, b, m, a, faces):
                assert type(v) is Q
                n += 1
                if v >= 0:
                    bad += 1
                    worst[face] = worst.get(face, 0) + 1
    return n, bad, noshape, worst


if __name__ == "__main__":
    import sys
    from multiprocessing import Pool
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    jobs = [(1, N, "d=g"), (2, N, "d>g"), (3, N, "S"),
            (4, N // 4, "not S", "S violated"), (5, N // 4, "d>g", "m too large"),
            (6, N // 4, "d>g", "V >= 1 with -p")]
    with Pool(4) as pool:
        for job, (n, bad, nos, worst) in zip(jobs, pool.starmap(run, jobs)):
            what = "claim   " if len(job) == 3 else "CONTROL "
            print(f"{what}{job[2]:6} {job[3] if len(job) > 3 else '':16} cities {job[1]:6}, corners {n:7}, "
                  f"derivative >= 0 at {bad:6}, no (b, m) for {nos} cities, by face {worst}", flush=True)
