#!/bin/sh
# Checks the TiDB dialect record against the recorded run of the probes on TiDB v8.5.3: translates
# probes_v8.5.3.result with sql2coq.py --dialect TiDB and prints the cases where the model differs from
# the server (the known differences are listed in README.md). Needs a built library (make).
#
#   tools/spec/tidb/check.sh
set -e
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
OUT="$ROOT/src/testing/suite_tidb_probes"
rm -rf "$OUT"
python3 "$ROOT/tools/spec/sql2coq.py" --dialect TiDB --lenient --outdir "$OUT" "$ROOT/tools/spec/tidb/probes_v8.5.3.result"
cd "$ROOT/src"
for f in testing/suite_tidb_probes/Spec_*.v; do
  coqc -R . SQLFS "$f"
done
