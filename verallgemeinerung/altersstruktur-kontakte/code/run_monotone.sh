#!/bin/sh
# the same search, but no zigzag: both curves only rise or only fall with age; about 10 minutes on 4 cores
py=${PY:-python3}
for m in polymod United-Kingdom; do for d in du dd ud uu; do echo "$m p30e~$d"; done; done |
xargs -P ${JOBS:-4} -L 1 sh -c "$py distance.py \$0 \$1 3 6 12 30 > results/distance/\$0-\$1.txt 2>&1"
