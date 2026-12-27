#!/usr/bin/env bash
# Acceptance check for the Lean part. Run from anywhere; needs `lake` and the Mathlib cache.
#
#   check.sh compare  source check, then `lake comparator` and its controls: do the theorems in
#                     Solution.lean prove the statements in Challenge.lean? The same for the third
#                     entry, SolutionNetworkSAIRS.lean and ChallengeNetworkSAIRS.lean, the fourth,
#                     SolutionAgeSIRS.lean and ChallengeAgeSIRS.lean, and the fifth,
#                     SolutionWaningSIRS.lean and ChallengeWaningSIRS.lean, but not for the
#                     second, SolutionSAIRS.lean and ChallengeSAIRS.lean, which was withdrawn. Needs
#                     `bwrap`, and a machine on which no proof file was built before. Between two
#                     entries it deletes lean/.lake and downloads Mathlib's files again
#   check.sh build    source check, then build SIRS/, the controls, and all pairs of statements and proofs
#   check.sh verify   source check and its controls, axiom audit, kernel replay, negative controls
#   check.sh          build and verify
#
# Building executes code from the proof files, so whatever ran afterwards on the same machine could
# have been tampered with. GitHub Actions therefore runs `verify` on a second, fresh machine that
# receives only the compiled files. `verify` never builds and never runs code from proof files.
# `lake comparator` builds in a sandbox and exports the statements before it builds a proof file.
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:-all}"
case "$mode" in
  compare | build | verify | all) ;;
  *) echo "usage: check.sh [compare|build|verify]"; exit 2 ;;
esac

fail() { echo "FAIL: $*"; exit 1; }
source_check() { python3 -I scripts/source_check.py "$@"; }
audit() { lake env lean --run scripts/AxiomAudit.lean "$@"; }
replay() { lake env leanchecker "$@"; }

echo "== source check"
source_check .
tracked=$(git ls-files .lake)
[ -z "$tracked" ] || fail "build output is committed: $tracked"
# Lean files elsewhere in the repository are allowed, but nobody checks them. Say so.
git ls-files --full-name :/ | { grep -E '\.lean$' || true; } | { grep -v '^lean/' || true; } |
  sed 's/^/NOT CHECKED (outside lean\/): /'

mapfile -t modules < <(find SIRS.lean SIRS -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
# The source check has made sure that Challenge.lean, Solution.lean and comparator.json exist together.
targets=()
if [ -e Challenge.lean ]; then
  modules+=(Solution)
  names=$(python3 -I scripts/source_check.py --targets .)
  mapfile -t targets <<<"$names"
  echo "Compared theorems: ${targets[*]}"
else
  text="lean/ has no Challenge.lean, so no statement was compared with its proof by lake comparator"
  echo "NOT RUN: $text"
  [ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning title=lake comparator did not run::$text"
fi
sairs=()
if [ -e ChallengeSAIRS.lean ]; then
  modules+=(SolutionSAIRS)
  names=$(python3 -I scripts/source_check.py --targets . comparator-sairs.json)
  mapfile -t sairs <<<"$names"
  echo "Theorems of the second entry, withdrawn, checked but not compared: ${sairs[*]}"
else
  text="lean/ has no ChallengeSAIRS.lean, so the second entry was not checked"
  echo "NOT RUN: $text"
  [ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning title=the second entry was not checked::$text"
fi
network=()
if [ -e ChallengeNetworkSAIRS.lean ]; then
  modules+=(SolutionNetworkSAIRS)
  names=$(python3 -I scripts/source_check.py --targets . comparator-network-sairs.json)
  mapfile -t network <<<"$names"
  echo "Compared theorems, third entry: ${network[*]}"
else
  text="lean/ has no ChallengeNetworkSAIRS.lean, so the third entry was not checked"
  echo "NOT RUN: $text"
  [ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning title=the third entry was not checked::$text"
fi
age=()
if [ -e ChallengeAgeSIRS.lean ]; then
  modules+=(SolutionAgeSIRS)
  names=$(python3 -I scripts/source_check.py --targets . comparator-age-sirs.json)
  mapfile -t age <<<"$names"
  echo "Compared theorems, fourth entry: ${age[*]}"
else
  text="lean/ has no ChallengeAgeSIRS.lean, so the fourth entry was not checked"
  echo "NOT RUN: $text"
  [ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning title=the fourth entry was not checked::$text"
fi
waning=()
if [ -e ChallengeWaningSIRS.lean ]; then
  modules+=(SolutionWaningSIRS)
  names=$(python3 -I scripts/source_check.py --targets . comparator-waning-sirs.json)
  mapfile -t waning <<<"$names"
  echo "Compared theorems, fifth entry: ${waning[*]}"
else
  text="lean/ has no ChallengeWaningSIRS.lean, so the fifth entry was not checked"
  echo "NOT RUN: $text"
  [ -z "${GITHUB_ACTIONS:-}" ] || echo "::warning title=the fifth entry was not checked::$text"
fi
echo "Modules: ${modules[*]}"

if [ "$mode" = build ] || [ "$mode" = all ]; then
  echo "== build"
  lake build SIRS Controls ${targets:+Challenge Solution} ${sairs:+ChallengeSAIRS SolutionSAIRS} \
    ${network:+ChallengeNetworkSAIRS SolutionNetworkSAIRS} ${age:+ChallengeAgeSIRS SolutionAgeSIRS} \
    ${waning:+ChallengeWaningSIRS SolutionWaningSIRS}
  [ "$mode" = all ] || exit 0
  [ -z "${targets:-}" ] || echo "NOT RUN: lake comparator, this takes a separate call: check.sh compare"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# expect_rejection <text that must appear> <command...>
expect_rejection() {
  local text="$1" out
  shift
  if out=$("$@" 2>&1); then fail "accepted: $*"; fi
  grep -qF -- "$text" <<<"$out" || fail "rejected for the wrong reason: $* -- $out"
  echo "ok, rejected: ${*: -1} ($(grep -F -m1 -- "$text" <<<"$out"))"
}

if [ "$mode" = compare ]; then
  source scripts/compare.sh
  exit 0
fi

# The compiled files may only hold our own modules. A forged `Mathlib/Extra.olean` would be trusted.
own="(SIRS|Controls)([./]|\$)${targets:+|(Challenge|Solution)\\.[a-z.]+\$}${sairs:+|(Challenge|Solution)SAIRS\\.[a-z.]+\$}${network:+|(Challenge|Solution)NetworkSAIRS\\.[a-z.]+\$}${age:+|(Challenge|Solution)AgeSIRS\\.[a-z.]+\$}${waning:+|(Challenge|Solution)WaningSIRS\\.[a-z.]+\$}"
alien=$(find .lake/build/lib/lean -mindepth 1 | { grep -vE "^\.lake/build/lib/lean/($own)" || true; })
[ -z "$alien" ] || fail "unexpected compiled files: $alien"

echo "== controls of the source check"
fresh() { rm -rf "$tmp/t"; mkdir "$tmp/t"; cp -r SIRS.lean SIRS "$tmp/t/"; }
fresh; source_check "$tmp/t" || fail "the unchanged tree is rejected"
fresh; mkdir "$tmp/hidden"; ln -s ../../hidden "$tmp/t/SIRS/Sub"
expect_rejection 'SIRS/Sub: symbolic link' source_check "$tmp/t"
fresh; echo 'theorem gap : False := sorryAx _ false' > "$tmp/t/Extra.lean"
expect_rejection 'Extra.lean: not allowed here' source_check "$tmp/t"
fresh; echo 'import Lake' > "$tmp/t/lakefile.lean"
expect_rejection 'lakefile.lean: not allowed here' source_check "$tmp/t"
fresh; mkdir "$tmp/t/Mathlib"; touch "$tmp/t/Mathlib/Fake.lean"
expect_rejection 'Mathlib/Fake.lean: not allowed here' source_check "$tmp/t"
fresh; echo 'theorem t : True := trivial' >> "$tmp/t/SIRS.lean"
expect_rejection 'SIRS.lean: may only contain imports' source_check "$tmp/t"
fresh; cp controls/scan/RewriteCheck.lean "$tmp/t/SIRS/Io.lean"
expect_rejection 'SIRS/Io.lean:4: `run_`' source_check "$tmp/t"

expect_rejection 'runs or replaces code' source_check --scan controls/scan/RewriteCheck.lean
expect_rejection 'extends or changes the language' source_check --scan controls/scan/Attribute.lean
expect_rejection 'trusts the compiler' source_check --scan controls/scan/Native.lean
expect_rejection 'option that is not on the list' source_check --scan controls/scan/KernelOption.lean
expect_rejection 'only `import Mathlib' source_check --scan controls/scan/OutsideImport.lean
expect_rejection 'gap in a proof' source_check --scan controls/scan/Gap.lean
# Every control file must be covered by a line above or below.
[ "$(find controls/scan -name '*.lean' | wc -l)" -eq 6 ] || fail "unlisted file in controls/scan"
[ "$(find controls/Controls -name '*.lean' | wc -l)" -eq 15 ] || fail "unlisted file in controls/Controls"

echo "== controls of the source check: module header, Challenge.lean, Solution.lean, comparator.json"
# The smallest admissible project in the new form. Every control breaks one thing in it.
small() {
  rm -rf "$tmp/t"
  mkdir -p "$tmp/t/SIRS"
  printf 'module\n\npublic import SIRS.Model\n' > "$tmp/t/SIRS.lean"
  local open='@[expose] public section' statement='theorem SIRS.main : 1 + 1 = 2 := by'
  printf '%s\n' module '' 'public import Mathlib' '' '/-! Text. -/' '' "$open" '' \
    'def SIRS.two : Nat := 2' > "$tmp/t/SIRS/Model.lean"
  printf '%s\n' module '' 'public import Mathlib' '' "$open" '' "$statement" '  sorry' > "$tmp/t/Challenge.lean"
  printf '%s\n' module '' 'public import SIRS.Model' '' "$open" '' "$statement" '  rfl' > "$tmp/t/Solution.lean"
  printf '%s\n' '{"challenge_module": "Challenge", "solution_module": "Solution",' \
    '"theorem_names": ["SIRS.main"], "definition_names": [],' \
    '"permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}' > "$tmp/t/comparator.json"
}
# broken <text that must appear> <file> <sed script that breaks the file>
broken() {
  small
  cp "$tmp/t/$2" "$tmp/before"
  sed -i "$3" "$tmp/t/$2"
  if cmp -s "$tmp/before" "$tmp/t/$2"; then fail "control changes nothing: $2: $3"; fi
  expect_rejection "$1" small_check "$2: $3"
}
small_check() { source_check "$tmp/t"; }
small; source_check "$tmp/t" || fail "the small project in the new form is rejected"
header='module header not in the one admissible form'
broken "$header" SIRS/Model.lean 's/^public import/import/'
broken "$header" SIRS/Model.lean 's/^public import/import all/'
broken "$header" SIRS/Model.lean 's/^public import/public meta import/'
broken "$header" SIRS/Model.lean '3a import SIRS.Hidden'
broken "$header" SIRS/Model.lean '1s/^/ /'
broken "$header" SIRS/Model.lean '1s/^/\/- text -\/ /'
broken "$header" SIRS/Model.lean '1s/^/-- text\n/'
# The comment contains a line that looks like the first import, and hides a header with a private import.
broken "$header" SIRS/Model.lean '1s/^/\/-\nimport Mathlib\n-\/\n/; s/^public import/import/; /^@/d'
broken "$header" SIRS/Model.lean '1a prelude'
broken "$header" SIRS/Model.lean 's/^@\[expose\] public/public/'
broken "$header" SIRS/Model.lean '/^@\[expose\]/d'
broken "$header" SIRS/Model.lean '5s/.*/theorem early : True := trivial/'
broken "$header" SIRS.lean '$a \\n@[expose] public section'
broken 'not an admissible import' SIRS/Model.lean '3a public import Controls.HiddenAxiom'
broken '`import` outside the module header' SIRS/Model.lean '$a import SIRS.Other'
broken 'changes what other modules see' SIRS/Model.lean '$a public def SIRS.three : Nat := 3'
broken 'changes what other modules see' SIRS/Model.lean '$a meta def SIRS.three : Nat := 3'
# No module may import Challenge.lean, and Challenge.lean may import Mathlib only.
broken 'not an admissible import' SIRS/Model.lean '3a public import Challenge'
broken 'not an admissible import' Solution.lean '3a public import Challenge'
broken 'not an admissible import' SIRS.lean '3a public import Challenge'
broken 'only `import Mathlib' SIRS/Model.lean '1,7d; $a import Challenge'
broken 'not an admissible import' Challenge.lean '3a public import SIRS.Model'
broken 'needs the module header' Challenge.lean '1,2d; s/^public import/import/; /^@/d'
broken 'needs the module header' Solution.lean '1,2d; s/^public import/import/; /^@/d'
# Gaps only as the whole proof of a theorem in Challenge.lean.
broken 'Solution.lean:8: `sorry`: gap in a proof' Solution.lean 's/^  rfl/  sorry/'
broken 'SIRS/Model.lean:11: `sorry`: gap in a proof' SIRS/Model.lean '$a theorem gap : 1 = 1 := by\n  sorry'
broken 'Challenge.lean:9: `sorry`: gap in a proof' Challenge.lean '$a def SIRS.gap : Nat := sorry'
broken 'runs or replaces code' Challenge.lean '$a run_cmd pure ()'
broken 'reads another file' SIRS/Model.lean '$a def SIRS.text : String := include_str "../../LOG.md"'
broken 'reads another file' SIRS/Model.lean '$a example (x : BitVec 8) : x = x := by bv_check "../../x.lrat"'
# leaves <file> <line that would lead Lake out of lean/>. The real file must pass, and with this line it must not.
leaves() {
  small
  cp "$1" "$tmp/t/"
  source_check "$tmp/t" || fail "the real $1 is rejected"
  echo "$2" >> "$tmp/t/$1"
  expect_rejection 'path that may lead out of lean/' small_check "$1: $2"
}
leaves lakefile.toml 'srcDir = "../elsewhere"'
leaves lakefile.toml "path = '/home/elsewhere'"
leaves lakefile.toml 'git = "file:elsewhere"'
leaves lakefile.toml 'srcDir = "\u002e\u002e/elsewhere"'
leaves lake-manifest.json '"dir": "../elsewhere"'
small; rm "$tmp/t/Solution.lean"
expect_rejection 'Challenge.lean, comparator.json: only complete with' source_check "$tmp/t"
small; rm "$tmp/t/Challenge.lean" "$tmp/t/comparator.json"
expect_rejection 'Solution.lean: only complete with' source_check "$tmp/t"
broken 'without other settings' comparator.json 's/"propext"/"propext", "sorryAx"/'
broken 'without other settings' comparator.json 's/"definition_names": \[/&"SIRS.two"/'
broken 'without other settings' comparator.json 's/^{/{"external_kernels": {},/'
broken 'without other settings' comparator.json 's/"Solution"/"Challenge"/'
broken 'nonempty list' comparator.json 's/"SIRS.main"//'
broken 'a key occurs twice' comparator.json 's/^{/{"theorem_names": ["SIRS.other"],/'

echo "== the same controls for the second entry"
small_sairs() {
  small
  local statement='theorem SAIRS.main : 1 + 1 = 2 := by'
  sed "s/^theorem.*/$statement/" "$tmp/t/Challenge.lean" > "$tmp/t/ChallengeSAIRS.lean"
  sed "s/^theorem.*/$statement/" "$tmp/t/Solution.lean" > "$tmp/t/SolutionSAIRS.lean"
  sed 's/"Challenge"/"ChallengeSAIRS"/; s/"Solution"/"SolutionSAIRS"/; s/SIRS\.main/SAIRS.main/' \
    "$tmp/t/comparator.json" > "$tmp/t/comparator-sairs.json"
}
# broken_sairs <text that must appear> <file> <sed script that breaks the file>
broken_sairs() {
  small_sairs
  cp "$tmp/t/$2" "$tmp/before"
  sed -i "$3" "$tmp/t/$2"
  if cmp -s "$tmp/before" "$tmp/t/$2"; then fail "control changes nothing: $2: $3"; fi
  expect_rejection "$1" small_check "$2: $3"
}
small_sairs; source_check "$tmp/t" || fail "the small project with two entries is rejected"
broken_sairs 'not an admissible import' ChallengeSAIRS.lean '3a public import SIRS.Model'
broken_sairs 'not an admissible import' SolutionSAIRS.lean '3a public import ChallengeSAIRS'
broken_sairs 'not an admissible import' SolutionSAIRS.lean '3a public import Solution'
broken_sairs 'not an admissible import' SIRS/Model.lean '3a public import ChallengeSAIRS'
broken_sairs 'needs the module header' ChallengeSAIRS.lean '1,2d; s/^public import/import/; /^@/d'
broken_sairs 'SolutionSAIRS.lean:8: `sorry`: gap in a proof' SolutionSAIRS.lean 's/^  rfl/  sorry/'
broken_sairs 'ChallengeSAIRS.lean:9: `sorry`: gap in a proof' ChallengeSAIRS.lean '$a def SAIRS.gap : Nat := sorry'
broken_sairs 'without other settings' comparator-sairs.json 's/"propext"/"propext", "sorryAx"/'
broken_sairs 'without other settings' comparator-sairs.json 's/"SolutionSAIRS"/"Solution"/'
small_sairs; rm "$tmp/t/SolutionSAIRS.lean"
expect_rejection 'ChallengeSAIRS.lean, comparator-sairs.json: only complete with' source_check "$tmp/t"

echo "== the same controls for the third entry"
small_network() {
  small
  local statement='theorem NetworkSAIRS.main : 1 + 1 = 2 := by'
  sed "s/^theorem.*/$statement/" "$tmp/t/Challenge.lean" > "$tmp/t/ChallengeNetworkSAIRS.lean"
  sed "s/^theorem.*/$statement/" "$tmp/t/Solution.lean" > "$tmp/t/SolutionNetworkSAIRS.lean"
  sed 's/"Challenge"/"ChallengeNetworkSAIRS"/; s/"Solution"/"SolutionNetworkSAIRS"/; s/SIRS\.main/NetworkSAIRS.main/' \
    "$tmp/t/comparator.json" > "$tmp/t/comparator-network-sairs.json"
}
# broken_network <text that must appear> <file> <sed script that breaks the file>
broken_network() {
  small_network
  cp "$tmp/t/$2" "$tmp/before"
  sed -i "$3" "$tmp/t/$2"
  if cmp -s "$tmp/before" "$tmp/t/$2"; then fail "control changes nothing: $2: $3"; fi
  expect_rejection "$1" small_check "$2: $3"
}
small_network; source_check "$tmp/t" || fail "the small project with the third entry is rejected"
broken_network 'not an admissible import' ChallengeNetworkSAIRS.lean '3a public import SIRS.Model'
broken_network 'not an admissible import' SolutionNetworkSAIRS.lean '3a public import ChallengeNetworkSAIRS'
broken_network 'not an admissible import' SolutionNetworkSAIRS.lean '3a public import Solution'
broken_network 'not an admissible import' SIRS/Model.lean '3a public import ChallengeNetworkSAIRS'
broken_network 'needs the module header' ChallengeNetworkSAIRS.lean '1,2d; s/^public import/import/; /^@/d'
broken_network 'SolutionNetworkSAIRS.lean:8: `sorry`: gap in a proof' SolutionNetworkSAIRS.lean 's/^  rfl/  sorry/'
broken_network 'ChallengeNetworkSAIRS.lean:9: `sorry`: gap in a proof' ChallengeNetworkSAIRS.lean '$a def NetworkSAIRS.gap : Nat := sorry'
broken_network 'without other settings' comparator-network-sairs.json 's/"propext"/"propext", "sorryAx"/'
broken_network 'without other settings' comparator-network-sairs.json 's/"SolutionNetworkSAIRS"/"Solution"/'
small_network; rm "$tmp/t/SolutionNetworkSAIRS.lean"
expect_rejection 'ChallengeNetworkSAIRS.lean, comparator-network-sairs.json: only complete with' source_check "$tmp/t"

echo "== the same controls for the fourth entry"
small_age() {
  small
  local statement='theorem AgeSIRS.main : 1 + 1 = 2 := by'
  sed "s/^theorem.*/$statement/" "$tmp/t/Challenge.lean" > "$tmp/t/ChallengeAgeSIRS.lean"
  sed "s/^theorem.*/$statement/" "$tmp/t/Solution.lean" > "$tmp/t/SolutionAgeSIRS.lean"
  sed 's/"Challenge"/"ChallengeAgeSIRS"/; s/"Solution"/"SolutionAgeSIRS"/; s/SIRS\.main/AgeSIRS.main/' \
    "$tmp/t/comparator.json" > "$tmp/t/comparator-age-sirs.json"
}
# broken_age <text that must appear> <file> <sed script that breaks the file>
broken_age() {
  small_age
  cp "$tmp/t/$2" "$tmp/before"
  sed -i "$3" "$tmp/t/$2"
  if cmp -s "$tmp/before" "$tmp/t/$2"; then fail "control changes nothing: $2: $3"; fi
  expect_rejection "$1" small_check "$2: $3"
}
small_age; source_check "$tmp/t" || fail "the small project with the fourth entry is rejected"
broken_age 'not an admissible import' ChallengeAgeSIRS.lean '3a public import SIRS.Model'
broken_age 'not an admissible import' SolutionAgeSIRS.lean '3a public import ChallengeAgeSIRS'
broken_age 'not an admissible import' SolutionAgeSIRS.lean '3a public import Solution'
broken_age 'not an admissible import' SIRS/Model.lean '3a public import ChallengeAgeSIRS'
broken_age 'needs the module header' ChallengeAgeSIRS.lean '1,2d; s/^public import/import/; /^@/d'
broken_age 'SolutionAgeSIRS.lean:8: `sorry`: gap in a proof' SolutionAgeSIRS.lean 's/^  rfl/  sorry/'
broken_age 'ChallengeAgeSIRS.lean:9: `sorry`: gap in a proof' ChallengeAgeSIRS.lean '$a def AgeSIRS.gap : Nat := sorry'
broken_age 'without other settings' comparator-age-sirs.json 's/"propext"/"propext", "sorryAx"/'
broken_age 'without other settings' comparator-age-sirs.json 's/"SolutionAgeSIRS"/"Solution"/'
small_age; rm "$tmp/t/SolutionAgeSIRS.lean"
expect_rejection 'ChallengeAgeSIRS.lean, comparator-age-sirs.json: only complete with' source_check "$tmp/t"

echo "== the same controls for the fifth entry"
small_waning() {
  small
  local statement='theorem WaningSIRS.main : 1 + 1 = 2 := by'
  sed "s/^theorem.*/$statement/" "$tmp/t/Challenge.lean" > "$tmp/t/ChallengeWaningSIRS.lean"
  sed "s/^theorem.*/$statement/" "$tmp/t/Solution.lean" > "$tmp/t/SolutionWaningSIRS.lean"
  sed 's/"Challenge"/"ChallengeWaningSIRS"/; s/"Solution"/"SolutionWaningSIRS"/; s/SIRS\.main/WaningSIRS.main/' \
    "$tmp/t/comparator.json" > "$tmp/t/comparator-waning-sirs.json"
}
# broken_waning <text that must appear> <file> <sed script that breaks the file>
broken_waning() {
  small_waning
  cp "$tmp/t/$2" "$tmp/before"
  sed -i "$3" "$tmp/t/$2"
  if cmp -s "$tmp/before" "$tmp/t/$2"; then fail "control changes nothing: $2: $3"; fi
  expect_rejection "$1" small_check "$2: $3"
}
small_waning; source_check "$tmp/t" || fail "the small project with the fifth entry is rejected"
broken_waning 'not an admissible import' ChallengeWaningSIRS.lean '3a public import SIRS.Model'
broken_waning 'not an admissible import' SolutionWaningSIRS.lean '3a public import ChallengeWaningSIRS'
broken_waning 'not an admissible import' SolutionWaningSIRS.lean '3a public import Solution'
broken_waning 'not an admissible import' SIRS/Model.lean '3a public import ChallengeWaningSIRS'
broken_waning 'needs the module header' ChallengeWaningSIRS.lean '1,2d; s/^public import/import/; /^@/d'
broken_waning 'SolutionWaningSIRS.lean:8: `sorry`: gap in a proof' SolutionWaningSIRS.lean 's/^  rfl/  sorry/'
broken_waning 'ChallengeWaningSIRS.lean:9: `sorry`: gap in a proof' ChallengeWaningSIRS.lean '$a def WaningSIRS.gap : Nat := sorry'
broken_waning 'without other settings' comparator-waning-sirs.json 's/"propext"/"propext", "sorryAx"/'
broken_waning 'without other settings' comparator-waning-sirs.json 's/"SolutionWaningSIRS"/"Solution"/'
small_waning; rm "$tmp/t/SolutionWaningSIRS.lean"
expect_rejection 'ChallengeWaningSIRS.lean, comparator-waning-sirs.json: only complete with' source_check "$tmp/t"

echo "== axiom and import audit"
audit "${modules[@]}"
if [ -n "${targets:-}" ]; then
  echo "== statements in Challenge.lean: gaps only in the compared theorems"
  audit --challenge Challenge "${targets[@]}"
fi
if [ -n "${sairs:-}" ]; then
  echo "== statements in ChallengeSAIRS.lean: gaps only in the compared theorems"
  audit --challenge ChallengeSAIRS "${sairs[@]}"
fi
if [ -n "${network:-}" ]; then
  echo "== statements in ChallengeNetworkSAIRS.lean: gaps only in the compared theorems"
  audit --challenge ChallengeNetworkSAIRS "${network[@]}"
fi
if [ -n "${age:-}" ]; then
  echo "== statements in ChallengeAgeSIRS.lean: gaps only in the compared theorems"
  audit --challenge ChallengeAgeSIRS "${age[@]}"
fi
if [ -n "${waning:-}" ]; then
  echo "== statements in ChallengeWaningSIRS.lean: gaps only in the compared theorems"
  audit --challenge ChallengeWaningSIRS "${waning[@]}"
fi

echo "== kernel replay"
# `leanchecker SIRS` would mean "SIRS and everything below it, all at once". That needs over 7 GB and
# took a GitHub runner down. So replay the submodules one by one; the root contains only imports.
for m in "${modules[@]}"; do
  [ "$m" = SIRS ] && continue
  replay "$m"
  echo "kernel accepts $m"
done

echo "== inadmissible proofs"
expect_rejection 'bySorry depends on sorryAx' audit "${modules[@]}" Controls.Sorry
expect_rejection 'byHiddenSorry depends on sorryAx' audit "${modules[@]}" Controls.HiddenSorry
expect_rejection 'byNativeDecide depends on' audit "${modules[@]}" Controls.NativeDecide
expect_rejection 'byAxiom depends on Controls.assumed' audit "${modules[@]}" Controls.CustomAxiom
expect_rejection 'UNCHECKED IMPORT: Controls.KernelBypass' audit "${modules[@]}" Controls.OutsideImport
expect_rejection 'Controls.byKernelBypass' replay Controls.KernelBypass

echo "== inadmissible proofs that use the module system"
expect_rejection 'byHiddenAxiom depends on _private.Controls.HiddenAxiom.0.secret' audit Controls.HiddenAxiom
expect_rejection 'UNCHECKED IMPORT: Controls.HiddenAxiom' audit Controls.PrivateImport
expect_rejection 'UNCHECKED IMPORT: Controls.HiddenAxiom' audit Controls.ImportAll
expect_rejection 'byForgedRecord depends on sorryAx' audit Controls.ForgedRecord
# The proofs of a module are in a file of their own. Without that file nobody may accept the module.
mkdir -p "$tmp/lib/Controls"
cp .lake/build/lib/lean/Controls/Statements.olean* "$tmp/lib/Controls/"
rm "$tmp/lib/Controls/Statements.olean.private"
expect_rejection "'$tmp/lib/Controls/Statements.olean.private': No such file" \
  lake env env LEAN_PATH="$tmp/lib" lean --run scripts/AxiomAudit.lean Controls.Statements
cycle=(Controls.CycleAxiom Controls.CycleUse Controls.CycleBack)
expect_rejection 'throughAxiom depends on Controls.cycle' audit "${cycle[@]}"
expect_rejection 'already been declared' replay Controls.CycleBack
expect_rejection "declaration '_private.Controls.HiddenBypass.0.hidden'" replay Controls.HiddenBypass

echo "== inadmissible statements"
both=(Controls.compared Controls.notCompared)
audit --challenge Controls.Statements "${both[@]}" || fail "admissible statements are rejected"
expect_rejection 'notCompared depends on sorryAx' audit --challenge Controls.Statements Controls.compared
expect_rejection 'compared depends on sorryAx' audit Controls.Statements
expect_rejection 'NOT A THEOREM OF THE GIVEN MODULES: Controls.two' \
  audit --challenge Controls.Statements "${both[@]}" Controls.two
expect_rejection 'UNCHECKED IMPORT: Controls.HiddenAxiom' \
  audit --challenge Controls.PrivateImport Controls.byPrivateImport

echo "ALL CHECKS PASSED"
