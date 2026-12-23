#!/bin/sh
# Usage: sh run.sh LEAN_DIR   (the folder lean/ of pull request 158, already built with `lake build SIRS`)
# Under a minute. Lean prints only axioms if everything is accepted.
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in ausgeschrieben anschluss abschnitt8a_beispiel; do
  cp "$here/$f.lean.txt" "$tmp/$f.lean"
  (cd "$1" && lake env lean "$tmp/$f.lean") > "$here/results/$f.txt" 2>&1 || echo "FAILED: $f"
done
for i in 1 2; do python3 -I "$here/network.py" "$i" > "$here/results/network_$i.txt" & done
wait
