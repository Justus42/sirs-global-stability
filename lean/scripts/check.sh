#!/usr/bin/env bash
# Acceptance check for the Lean part. Run from anywhere; needs `lake` and the Mathlib cache.
#   1. build everything below SIRS/
#   2. no `sorry`, `admit` or `native_decide` in the sources
#   3. axiom audit of every declaration
#   4. independent replay of every declaration through the Lean kernel
#   5. negative controls: each inadmissible proof in controls/ must be rejected
set -euo pipefail
cd "$(dirname "$0")/.."

audit() { lake env lean --run scripts/AxiomAudit.lean "$@"; }
replay() { lake env leanchecker "$@"; }

mapfile -t modules < <(find SIRS.lean SIRS -name '*.lean' | sort | sed 's/\.lean$//; s#/#.#g')
echo "Modules: ${modules[*]}"

echo "== 1. build"
lake build SIRS

echo "== 2. source scan"
if grep -rnwE 'sorry|admit|native_decide' SIRS.lean SIRS; then
  echo "FAIL: forbidden word in the sources"; exit 1
fi

echo "== 3. axiom audit"
audit "${modules[@]}"

echo "== 4. kernel replay"
# `leanchecker SIRS` would mean "SIRS and everything below it, all at once". That needs over 7 GB and
# took a GitHub runner down. So replay the submodules one by one; the root may only contain imports.
if grep -vE '^(import SIRS\.[A-Za-z0-9_.]+)?$' SIRS.lean; then
  echo "FAIL: SIRS.lean may only contain imports"; exit 1
fi
for m in "${modules[@]}"; do
  [ "$m" = SIRS ] && continue
  replay "$m"
  echo "kernel accepts $m"
done

echo "== 5. negative controls"
lake build Controls
# expect_rejection <tool> <module> <text that must appear in the output>
expect_rejection() {
  local out
  if out=$("$1" "$2" 2>&1); then
    echo "FAIL: $1 accepted $2"; exit 1
  fi
  if ! grep -qF -- "$3" <<<"$out"; then
    echo "FAIL: $1 rejected $2 for the wrong reason:"; echo "$out"; exit 1
  fi
  echo "ok: $1 rejects $2 ($(grep -F -m1 -- "$3" <<<"$out"))"
}
expect_rejection audit Controls.Sorry 'depends on sorryAx'
expect_rejection audit Controls.HiddenSorry 'byHiddenSorry depends on sorryAx'
expect_rejection audit Controls.NativeDecide 'byNativeDecide depends on'
expect_rejection audit Controls.CustomAxiom 'byAxiom depends on Controls.assumed'
expect_rejection replay Controls.KernelBypass 'Controls.byKernelBypass'
# Every control file must be covered by a line above.
expected=5
found=$(find controls -name '*.lean' | wc -l)
[ "$found" -eq "$expected" ] || { echo "FAIL: $found control files, $expected checked"; exit 1; }

echo "ALL CHECKS PASSED"
