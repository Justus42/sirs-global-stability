"""Example E2: the classical form fails (exact certificate from numerik/), condition B holds."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "numerik"))
import numpy as np
from certificates import verify
from weights import System, find_weights

from coupled import EXAMPLES, Coupled

W, x, y, z, mu, eta = EXAMPLES["E2"]
S = Coupled(W, x, y, z, mu)
r = find_weights(System(np.array(S.W, float), np.array(S.gamma, float), np.array(S.delta, float)),
                 np.random.default_rng(4))
ok, low = verify(S.W, S.gamma, S.delta, S.y, r["cert_y"], r["cert_z"], r["multipliers"])
print("E2, classical form with weights >= 0:", r["status"], "with", len(r["multipliers"]),
      "states; exactly verified:", ok, "; smallest sum %.3g" % low)
print("E2, coupled form, condition B:", S.condition_B(eta)[0])
