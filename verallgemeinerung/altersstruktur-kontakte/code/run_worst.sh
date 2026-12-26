#!/bin/sh
# targeted search inside the published ranges; about 10 minutes on 4 cores
py=${PY:-python3}
for s in pertussis pertussis-boost rsv-partial rsv-seirs box; do
  for m in polymod physical United-Kingdom Japan; do echo "$s $m"; done
done | xargs -P ${JOBS:-4} -L 1 sh -c "$py worst.py \$0 \$1 1 > results/worst/\$0-\$1.txt 2>&1"
