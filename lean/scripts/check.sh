#!/usr/bin/env bash
# Acceptance check for the Lean part. Run from anywhere; needs `lake` and the Mathlib cache.
#
#   check.sh build    source check, then build SIRS/ and the controls
#   check.sh verify   source check and its controls, axiom audit, kernel replay, negative controls
#   check.sh          both
#
# Building executes code from the proof files, so whatever ran afterwards on the same machine could
# have been tampered with. GitHub Actions therefore runs `verify` on a second, fresh machine that
# receives only the compiled files. `verify` never builds and never runs code from proof files.
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:-all}"
case "$mode" in build | verify | all) ;; *) echo "usage: check.sh [build|verify]"; exit 2 ;; esac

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
echo "Modules: ${modules[*]}"

if [ "$mode" != verify ]; then
  echo "== build"
  lake build SIRS Controls
  [ "$mode" = all ] || exit 0
fi

# expect_rejection <text that must appear> <command...>
expect_rejection() {
  local text="$1" out
  shift
  if out=$("$@" 2>&1); then fail "accepted: $*"; fi
  grep -qF -- "$text" <<<"$out" || fail "rejected for the wrong reason: $* -- $out"
  echo "ok, rejected: ${*: -1} ($(grep -F -m1 -- "$text" <<<"$out"))"
}

# The compiled files may only hold our own modules. A forged `Mathlib/Extra.olean` would be trusted.
alien=$(find .lake/build/lib/lean -mindepth 1 | { grep -vE '^\.lake/build/lib/lean/(SIRS|Controls)([./]|$)' || true; })
[ -z "$alien" ] || fail "unexpected compiled files: $alien"

echo "== controls of the source check"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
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
[ "$(find controls/Controls -name '*.lean' | wc -l)" -eq 6 ] || fail "unlisted file in controls/Controls"

echo "== axiom and import audit"
audit "${modules[@]}"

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

echo "ALL CHECKS PASSED"
