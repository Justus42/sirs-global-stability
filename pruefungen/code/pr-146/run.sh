#!/usr/bin/env bash
# Repeats the checks of pruefungen/pr-146.md. Usage: run.sh LEAN_PROJECT (the folder lean/ at the commit under review, built
# with `lake build SIRS`; from 94bbdd1 on, before that the folder was called Certificate). Needs python3 with numpy and scipy. The comparison with three kernels needs `bwrap` and is
# described in the report.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); lean=$(cd "$1" && pwd); data=$lean/SIRS/Unordered/Counterexample/CertificateData
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp "$here/Schluss.lean.txt" "$tmp/Schluss.lean"
(cd "$lean" && lake env lean "$tmp/Schluss.lean")
python3 "$here/check_data.py" "$data"
python3 "$here/own_wave.py" "$data"
python3 "$here/falsify.py" "$lean"
