#!/bin/sh
# search for the age contrast that would be needed; about 40 minutes on 4 cores.  @12: R0 at least 12
py=${PY:-python3}
[ $# -gt 0 ] || set -- x10 p30e r x5 p30e@12 p7e p130e
{ for d in "$@"; do for m in polymod United-Kingdom; do echo "$m $d"; done; done; echo "physical p30e"; } |
xargs -P ${JOBS:-4} -L 1 sh -c "$py distance.py \$0 \$1 2 3 6 12 30 > results/distance/\$0-\$1.txt 2>&1"
