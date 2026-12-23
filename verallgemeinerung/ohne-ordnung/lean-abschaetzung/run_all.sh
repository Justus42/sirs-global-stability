#!/usr/bin/env bash
# Everything in the report that was tried out. usage: run_all.sh SOL.npz WORKDIR
# Needs numpy, scipy, the Lean toolchain of lean/ (with its nanoda_bin and con-ron) and a built lean/SIRS.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); lean="$here/../../../lean"; out="$here/results"
sol=$(realpath "$1"); mkdir -p "$2"; cd "$2"
timed() { python3 -c '
import resource, subprocess, sys, time
t = time.time(); r = subprocess.run(sys.argv[1:], capture_output=True, text=True); u = resource.getrusage(resource.RUSAGE_CHILDREN)
text = (r.stdout + r.stderr).strip().splitlines()
print("\n".join(x[:160] for x in text if "accepted" in x or "axioms" in x or "error" in x))
print("exit code %d, %.1f s, %.0f MB" % (r.returncode, time.time() - t, u.ru_maxrss / 1024))' "$@"; }
python3 "$here/ring_map.py" "$sol" | tee "$out/ring_map.txt"
python3 "$here/full_model.py" 1e-3 1e-4 1e-5 1e-6 | tee "$out/full_model.txt"
python3 "$here/taylor.py" 4 13 11 50 38 1e-9 | tee "$out/taylor.txt"
prefix=$(cd "$lean" && lean --print-prefix); export PATH="$prefix/bin:$PATH" LEAN_PATH="$PWD"
{ python3 "$here/gen_matrix.py" Matrix.lean; python3 "$here/gen_matrix.py" MatrixBad.lean bad
  for x in 0 1 2 3; do python3 "$here/gen_variation.py" "Var$x.lean" 0 200 $x; done
  python3 "$here/gen_variation.py" VarBad.lean 0 200 3 bad
  for x in Matrix Var0 Var1 Var2 Var3 MatrixBad VarBad; do
    echo "== $x: $(stat -c %s $x.lean) bytes"; echo "lean:"; timed lean -o $x.olean $x.lean
    case $x in *Bad) continue;; Matrix) names=$(seq 0 20 | sed 's/^/ok/');; *) names=okV;; esac
    # shellcheck disable=SC2086
    leanexport $x -- $names > $x.ndjson
    echo "{\"export_file_path\":\"$x.ndjson\",\"use_stdin\":false,\"num_threads\":1,\"stack_size_bytes\":1073741824,\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"nat_extension\":true,\"string_extension\":true,\"pp_to_stdout\":false,\"print_success_message\":true}" > $x.json
    echo "nanoda:"; timed nanoda_bin $x.json; echo "con-ron:"; timed con-ron --jobs=1 $x.ndjson
  done; } 2>&1 | tee "$out/kernel.txt"
{ for x in Endgame MatrixSound FastVariable; do echo "== $x"; (cd "$lean" && lake env lean "$here/$x.lean.txt"); done; } 2>&1 | tee "$out/proofs.txt"
