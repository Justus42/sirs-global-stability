#!/usr/bin/env bash
# Repeats the comparison of pruefungen/pr-160.md. Usage: run.sh LEAN_DIR
# LEAN_DIR is the folder lean/ of a throwaway clone at 66c0c87, without .lake/build, after `lake exe cache get`.
# Needs bubblewrap 0.12.0 (see .github/workflows/lean.yml). It adds two files and two lines to lakefile.toml there.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); cd "$1"
[ ! -e .lake/build ] || { echo "LEAN_DIR was built before"; exit 1; }
bash "$here/controls.sh"
for f in Challenge160 Solution160; do
  cp "$here/$f.lean.txt" "$f.lean"
  grep -q "\"$f\"" lakefile.toml || printf '\n[[lean_lib]]\nname = "%s"\n' "$f" >> lakefile.toml
done
config=$(mktemp); trap 'rm -f "$config"' EXIT
sed "s#TOOLCHAIN#$(lean --print-prefix)#" "$here/comparator160.json" > "$config"
lake comparator --config "$config"
