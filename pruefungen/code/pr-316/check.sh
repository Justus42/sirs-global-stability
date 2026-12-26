#!/usr/bin/env bash
# Compiles Check.lean.txt. Usage: check.sh PATH/TO/lean
# Needs `lean` 4.37.1 and a finished `lake build SIRS.AgeStructure.ConvergenceMain SIRS.AgeStructure.SharpMain`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cp "$here/../pr-273/Plain.lean" "$T/"; cp "$here/Check.lean.txt" "$T/Check.lean"
cd "$1"
LEAN_PATH=$T:$(lake env printenv LEAN_PATH); export LEAN_PATH
lean -R "$T" -o "$T/Plain.olean" -i "$T/Plain.ilean" "$T/Plain.lean" > /dev/null
lean -R "$T" "$T/Check.lean"
