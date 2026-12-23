#!/usr/bin/env bash
# Aufruf: run.sh <Klon am Stand 8406a56>. Braucht lake und den Mathlib-Cache, rund 6 Minuten auf 4 Kernen.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$1/lean"
lake build SIRS Controls
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp "$here/Audit165.lean.txt" "$tmp/Audit165.lean"
lake env lean "$tmp/Audit165.lean"
for m in ThresholdStatement Extinction Threshold ThresholdExample; do
  lake env leanchecker "SIRS.VaccinatedNetwork.$m" && echo "kernel accepts SIRS.VaccinatedNetwork.$m"
done
mapfile -t modules < <(find SIRS.lean SIRS -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
lake env lean --run scripts/AxiomAudit.lean "${modules[@]}"
