export PATH=$HOME/.elan/bin:$PATH ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
cd /tmp/chk; LEAN_PATH=$(cat path.txt):/tmp/chk lean -o $1.olean $1.lean > $1.txt 2>&1; echo "$1 $?"
