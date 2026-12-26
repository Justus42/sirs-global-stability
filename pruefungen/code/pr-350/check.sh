#!/usr/bin/env bash
# Compiles Check.lean.txt. Usage: check.sh PATH/TO/lean
# Needs `lean` 4.37.1 and a finished `lake build SIRS`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cp "$here/../pr-273/Plain.lean" "$T/"; cp "$here/Check.lean.txt" "$T/Check.lean"
sed '/^#print\|^#check/d' "$here/../pr-316/Check.lean.txt" > "$T/Check316.lean"
cd "$1"
LEAN_PATH=$T:$(lake env printenv LEAN_PATH); export LEAN_PATH
for m in Plain Check316; do lean -R "$T" -o "$T/$m.olean" -i "$T/$m.ilean" "$T/$m.lean" > /dev/null; done
lean -R "$T" "$T/Check.lean"
