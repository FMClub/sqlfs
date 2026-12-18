#!/bin/sh
# Probes of MySQL 9.4.0 against MySQL 8.4.13 (and a later release, to tell a fix from a defect):
#
#   tools/spec/mysql94/run.sh OUTDIR NAME=HOST...      e.g. run.sh /tmp/out my84=172.17.0.2 my94=172.17.0.3
#
# Each server is a Docker image started with MYSQL_ALLOW_EMPTY_PASSWORD=1 (mysql:8.4.13, mysql:9.4.0, mysql:9.7)
# and reached by TCP as root. For every server, writes OUTDIR/{targeted,functions,queries}-NAME.jsonl: one line per
# statement with its rows as text, the types of its columns and its warnings, or its error (drive.py). Compare two
# servers with cmp.py. Needs pymysql.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="$1"; shift
mkdir -p "$OUT"
python3 "$HERE/gen_functions.py" > "$OUT/functions.sql"
python3 "$HERE/gen_queries.py" > "$OUT/queries.sql"
cp "$HERE/targeted.sql" "$OUT/targeted.sql"
for s in "$@"; do
  name=${s%%=*}; host=${s#*=}
  for c in targeted functions queries; do
    python3 "$HERE/drive.py" "$host" "$OUT/$c.sql" > "$OUT/$c-$name.jsonl"
  done
done
