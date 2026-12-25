#!/bin/sh
# search for the age contrast that would be needed; about 25 minutes on 4 cores
py=${PY:-python3}
{ for d in x10 p30e r x5 p7e x2 p130e; do for m in polymod United-Kingdom; do echo "$m $d"; done; done
  echo "physical x10"; echo "physical p30e"; echo "random x10"; } |
xargs -P ${JOBS:-4} -L 1 sh -c "$py distance.py \$0 \$1 2 3 6 12 30 > results/distance/\$0-\$1.txt 2>&1"
