#!/bin/sh
# Downloads the two public contact data sets into $1 (default /tmp/contact_data) and checks them.
set -e
d=${1:-/tmp/contact_data}; mkdir -p "$d"; cd "$d"
for f in hh_common contact_common participant_common; do
  curl -sfL -o $f.csv "https://zenodo.org/api/records/3874557/files/2008_Mossong_POLYMOD_$f.csv/content"
done
curl -sfL -o m.zip "https://zenodo.org/api/records/4287574/files/mobs-lab/mixing-patterns-v1.0.0.zip/content"
md5sum -c <<S
d7fb1359ad84dba8cce4c444063940aa  hh_common.csv
52baf32033bf780786fae6604043ec00  contact_common.csv
ac784c281a71e15c7e64eaf2d6365709  participant_common.csv
2959efe682701b56c1e30dbc71fa882e  m.zip
S
unzip -q -o m.zip '*country_level_M_overall*.csv' '*country_level_age_distribution*'
