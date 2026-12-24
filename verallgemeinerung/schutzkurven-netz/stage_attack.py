"""Stage chains only: 3 to 20 stages with free (unequal) mean durations, scaled to a margin inside the criterion (default 0.002; a negative one is the positive control). Usage: stage_attack.py [margin]
Is one city ever more uneven at the output?"""
import sys, numpy as np
from multiprocessing import Pool
from modes import *
MARGIN = float(sys.argv[1]) if len(sys.argv) > 1 else .002
def job(seed):
    rng = np.random.default_rng(seed); m = int(rng.choice([3, 3, 3, 4, 5, 8, 20])); d = np.exp(rng.normal(size=m)*rng.choice([0, .3, 1.])); k = scaled(('stages', list(d)), MARGIN)
    om = np.logspace(-5, 3, 100001); w = om[Phat(k, om).real.argmin()]; Q0 = rng.choice([.002, .02, .1, .3, 1., 2.])
    r = ratio_search(k, 16, 256, rng, 4, maxiter=300, Q0=Q0, Lrange=(1.5/w, 40/w), krange=(1e-5, 1e2)); r = [x for x in r if np.isfinite(x[0]) and x[3] > .5*Q0 and abs(x[0]-x[1]) < .02+.2*abs(x[0])]
    return (r[0][0]/w**2, r[0][0], m, Q0, w) if r else None
if __name__ == '__main__':
    with Pool(4) as p: R = [x for x in p.imap_unordered(job, range(400)) if x]
    R.sort(key=lambda x: x[1]); print(len(R), 'of 400 chains with a usable result; smallest gap/unevenness, stages, size, frequency:', *('%.6g' % z for z in R[0][1:])); print('violations (< -1e-7):', sum(x[1] < -1e-7 for x in R))
    for q in (.002, .02, .1, .3, 1., 2.): r = [x for x in R if x[3] == q]; print('size', q, len(r), 'min gap/unevenness %.6g, scaled by (omega/gamma)^2 %.6g' % (min(x[1] for x in r), min(x[0] for x in r)))
