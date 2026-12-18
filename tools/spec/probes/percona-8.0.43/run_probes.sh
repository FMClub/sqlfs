#!/bin/sh
# Run the probes of probes.txt on a server of the MySQL family and print "label|output" lines.
#   tools/spec/probes/percona-8.0.43/run_probes.sh CLIENT...
# CLIENT is the command line of a mysql client, for example
#   docker exec -i ps80 mysql -uroot -ppw
# Every query runs in its own client process with SET NAMES utf8mb4 (the mysql 8 client's default for the
# connection is not the server's), with warnings shown; rows are separated by ';' and columns by ' '.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
"$@" < "$HERE/setup.sql" 2>/dev/null
grep -v '^#' "$HERE/probes.txt" | grep -v '^$' | while IFS='|' read -r label query; do
  out=$(printf 'SET NAMES utf8mb4;\nUSE probe;\n%s;\n' "$query" | "$@" --batch --skip-column-names --show-warnings 2>&1 \
        | grep -v 'Using a password on the command line' | tr '\t' ' ' | tr '\n' ';')
  printf '%s|%s\n' "$label" "$out"
done
