# shellcheck shell=bash
# Mode `compare` of check.sh, which reads this file.
#
# `lake comparator` is part of the Lean toolchain, so `lean-toolchain` fixes its version, and also that
# of the two independent kernels that Palomar runs, nanoda and con-ron. It builds and exports
# Challenge.lean first, then Solution.lean, both in a sandbox. Then it checks that the statements and
# everything they mention are the same, that the proofs use only the three axioms, and that Lean's kernel
# and both other kernels accept the proofs.

command -v bwrap > /dev/null || fail "compare needs bubblewrap (bwrap) as a sandbox"
[ ! -e .lake/build ] || fail "compare needs a fresh start: proof files were built here before (lean/.lake/build)"
prefix=$(lean --print-prefix)
echo "$(lake --version), $(bwrap --version)"

# compare [CONFIG]: judges the project in the current directory with CONFIG, by default its
# comparator.json, plus the two kernels.
compare() {
  python3 -I - "$prefix" "$tmp/config.json" "${1:-comparator.json}" <<'PY' || return 1
import json, sys
prefix, out, source = sys.argv[1:]
config = json.load(open(source, encoding="utf-8"))
config["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"], "con-ron": [f"{prefix}/bin/con-ron"]}
json.dump(config, open(out, "w", encoding="utf-8"))
PY
  lake comparator --config "$tmp/config.json" 2>&1 | tee "$tmp/log" || return 1
  for kernel in 'Lean default' nanoda con-ron; do
    grep -qF "$kernel kernel accepts the solution" "$tmp/log" || { echo "no verdict of $kernel"; return 1; }
  done
}

echo "== controls of lake comparator"
# The smallest admissible pair, without Mathlib. Every control breaks one thing in it.
pair() {
  rm -rf "$tmp/p"
  mkdir -p "$tmp/p/Extra"
  cp lean-toolchain "$tmp/p/"
  printf '[[lean_lib]]\nname = "%s"\n' Challenge Solution Extra | sed '1i name = "pair"' > "$tmp/p/lakefile.toml"
  echo '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "pair", "lakeDir": ".lake", "fixedToolchain": false}' \
    > "$tmp/p/lake-manifest.json"
  echo '{"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["main"], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}' \
    > "$tmp/p/comparator.json"
  local start='module\n\n@[expose] public section\n\ndef two : Nat := 2\n\ntheorem main : 1 + 1 = two := by\n'
  printf "$start  sorry\n" > "$tmp/p/Challenge.lean"
  printf "$start  rfl\n" > "$tmp/p/Solution.lean"
  cp controls/Controls/Cycle*.lean controls/Controls/HiddenAxiom.lean "$tmp/p/Extra/"
  sed -i 's/^\(public \)\?import Controls/\1import Extra/' "$tmp/p/Extra/"*.lean
}
in_pair() { (cd "$tmp/p" && compare); }
# refused <text that must appear> <sed script that breaks Solution.lean>
refused() {
  pair
  cp "$tmp/p/Solution.lean" "$tmp/before"
  sed -i "$2" "$tmp/p/Solution.lean"
  if cmp -s "$tmp/before" "$tmp/p/Solution.lean"; then fail "control changes nothing: $2"; fi
  expect_rejection "$1" in_pair "$2"
}
pair; in_pair > "$tmp/out" || { cat "$tmp/out"; fail "the admissible pair is rejected"; }
echo "ok, accepted: the admissible pair"
refused 'Illegal axiom detected: '"'sorryAx'" 's/^  rfl/  sorry/'
refused 'statement do not match' 's/^theorem main : 1 + 1 = two/theorem main : 2 = two/'
refused 'does not match between challenge' 's/^def two : Nat := 2/def two : Nat := 1 + 1/'
refused 'Illegal axiom detected' 's/^@/import Extra.HiddenAxiom\n\n@/; s/^  rfl/  exact absurd Controls.byHiddenAxiom (by decide)/'
refused 'kernel rejected the solution' 's/^@/import Extra.CycleBack\n\n@/; s/^  rfl/  exact Controls.cycle.elim/'

# The entry of Challenge.lean comes first: no proof file has run here before, not even in the sandbox.
if [ -n "${targets:-}" ]; then
  echo "== lake comparator: Solution.lean proves the statements in Challenge.lean"
  compare || fail "lake comparator rejects Solution.lean"
  echo "COMPARISON PASSED"
else
  echo "NOT RUN: lake comparator on this project (see above). Only its controls ran."
fi

# Proof files may write to all of .lake while the sandbox runs them, and that includes Mathlib's compiled
# files. So every further entry starts with a new .lake. Mathlib's files come from its cache in the home folder,
# which the sandbox hides, or from the network.
new_lake() {
  echo "== new .lake for the $1 entry"
  rm -rf .lake
  lake exe cache get
  git diff --exit-code -- lake-manifest.json lean-toolchain || fail "the download changed the pinned versions"
  [ ! -e .lake/build ] || fail "the new .lake already contains built files"
}
# The second entry was withdrawn, so its statements are no longer compared with their proofs.
if [ -n "${sairs:-}" ]; then
  echo "NOT RUN: lake comparator on the second entry (withdrawn on 24 December 2026)."
fi
if [ -n "${network:-}" ]; then
  [ -z "${targets:-}" ] || new_lake third
  echo "== lake comparator: SolutionNetworkSAIRS.lean proves the statements in ChallengeNetworkSAIRS.lean"
  compare comparator-network-sairs.json || fail "lake comparator rejects SolutionNetworkSAIRS.lean"
  echo "COMPARISON OF THE THIRD ENTRY PASSED"
else
  echo "NOT RUN: lake comparator on the third entry (see above)."
fi
if [ -n "${age:-}" ]; then
  [ -z "${targets:-}${network:-}" ] || new_lake fourth
  echo "== lake comparator: SolutionAgeSIRS.lean proves the statements in ChallengeAgeSIRS.lean"
  compare comparator-age-sirs.json || fail "lake comparator rejects SolutionAgeSIRS.lean"
  echo "COMPARISON OF THE FOURTH ENTRY PASSED"
else
  echo "NOT RUN: lake comparator on the fourth entry (see above)."
fi
if [ -n "${waning:-}" ]; then
  [ -z "${targets:-}${network:-}${age:-}" ] || new_lake fifth
  echo "== lake comparator: SolutionWaningSIRS.lean proves the statements in ChallengeWaningSIRS.lean"
  compare comparator-waning-sirs.json || fail "lake comparator rejects SolutionWaningSIRS.lean"
  echo "COMPARISON OF THE FIFTH ENTRY PASSED"
else
  echo "NOT RUN: lake comparator on the fifth entry (see above)."
fi
