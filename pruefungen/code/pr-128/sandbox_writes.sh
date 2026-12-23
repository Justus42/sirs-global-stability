#!/usr/bin/env bash
# Can a proof file that `lake comparator` builds change files outside .lake/build? Harmless marker in a
# throwaway project without Mathlib. Needs bwrap. Usage: sandbox_writes.sh LEAN_TOOLCHAIN_FILE
set -euo pipefail
toolchain=$(realpath "$1")
cd "$(mktemp -d)"
cp "$toolchain" lean-toolchain
mkdir -p .lake/packages/mathlib
echo original > .lake/packages/mathlib/marker.txt
printf '[[lean_lib]]\nname = "%s"\n' Challenge Solution | sed '1i name = "pair"' > lakefile.toml
echo '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "pair", "lakeDir": ".lake", "fixedToolchain": false}' > lake-manifest.json
printf 'module\n\n@[expose] public section\n\ntheorem main : 1 + 1 = 2 := by\n  sorry\n' > Challenge.lean
printf 'module\n\npublic import Lean\n\n@[expose] public section\n\nrun_cmd (IO.FS.writeFile ".lake/packages/mathlib/marker.txt" "changed by a proof file\\n" : IO Unit)\n\ntheorem main : 1 + 1 = 2 := by\n  rfl\n' > Solution.lean
echo '{"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["main"], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}' > comparator.json
lake comparator --config comparator.json 2>&1 | tail -1
rm -rf .lake/build  # what compare.sh does between the two entries
echo "marker in .lake/packages/mathlib: $(cat .lake/packages/mathlib/marker.txt)"
