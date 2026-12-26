#!/bin/sh
# 5 sets x 400 random parameter sets; about 15 minutes on 4 cores
py=${PY:-python3}
for s in pertussis pertussis-boost rsv-partial box rsv-seirs; do
  for seed in 1 2 3 4; do echo "$s $seed"; done
done | xargs -P ${JOBS:-3} -L 1 sh -c "$py scan.py \$0 \$1 100 > results/scan/\$0-\$1.tsv 2>results/scan/\$0-\$1.err || echo FAILED \$0 \$1"
