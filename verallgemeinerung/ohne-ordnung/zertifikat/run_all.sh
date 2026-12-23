#!/usr/bin/env bash
# Regenerates the data files of the certificate, builds the theorem and runs the negative controls.
# Needs python3 with numpy and scipy, `lake` and the Mathlib cache. Takes about two minutes on four cores.
set -euo pipefail
cd "$(dirname "$0")"; mkdir -p results
lean=$(cd ../../../lean && pwd); mod=SIRS.Unordered.Counterexample.CertificateData.Main
python3 wave.py > results/wave.txt
python3 generate.py "$lean/SIRS/Unordered/Counterexample/CertificateData" > results/generate.txt
(cd "$lean" && lake build "$mod")
printf 'import %s\n#check SIRS.Unified.Unordered.Counterexample.exists_certificate\n#print axioms SIRS.Unified.Unordered.Counterexample.exists_certificate\n' "$mod" > work/axioms.lean
(cd "$lean" && lake env lean "$OLDPWD/work/axioms.lean") > results/axioms.txt
python3 controls.py "$lean" > results/controls.txt
cat results/*.txt
