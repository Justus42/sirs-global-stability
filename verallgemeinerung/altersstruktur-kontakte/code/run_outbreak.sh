#!/bin/sh
# lasting waves next to a stable steady state? about 10 minutes on 4 cores
py=${PY:-python3}
{ for r in 2 3 4.4 6 8 12 16; do echo "boost-grid $r"; done
  for s in 1 2 3; do echo "pertussis-boost $s"; echo "pertussis $s"; done; echo "rsv-seirs 1"; } |
xargs -P ${JOBS:-4} -L 1 sh -c "$py outbreak.py \$0 \$1 4 > results/outbreak/\$0-\$1.txt 2>&1"
