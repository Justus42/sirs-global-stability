#!/usr/bin/env bash
# Compiles Check.lean.txt. Usage: check.sh PATH/TO/lean
# Needs `lean` 4.37.1 and a finished `lake build SIRS.FixedProtection.Main SIRS.FixedProtection.Compare`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cp "$here/Check.lean.txt" "$T/Check.lean"; cd "$1"
LEAN_PATH=$(lake env printenv LEAN_PATH) lean -R "$T" "$T/Check.lean"
