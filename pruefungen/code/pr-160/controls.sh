# Runs only the controls of the repository's scripts/compare.sh. Start in a folder lean/ without .lake/build.
set -euo pipefail
fail() { echo "FAIL: $*"; exit 1; }
eval "$(sed -n '/^expect_rejection() {/,/^}/p' scripts/check.sh)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
targets=(); sairs=()
source scripts/compare.sh
